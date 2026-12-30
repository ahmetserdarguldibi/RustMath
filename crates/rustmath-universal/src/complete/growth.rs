//! Dominant term on a half line.
//!
//! Write the expression as Σ kᵢ yᵃ exp(p(y)) for y = |x| ≥ r, where kᵢ is an
//! interval that covers every bounded factor. If one term exceeds the sum of
//! the others there, the expression has no root on the half line.
use super::*;

#[derive(Clone)]
struct Term {
    k: I,
    a: i32,
    /// Coefficients of y, y², … in the exponent.
    p: Vec<I>,
}
type Terms = Vec<Term>;

fn trim(mut p: Vec<I>) -> Vec<I> {
    while p.last().is_some_and(|x| x.lo == 0. && x.hi == 0.) {
        p.pop();
    }
    p
}
fn combine(p: &[I], q: &[I], sign: f64) -> Vec<I> {
    let at = |v: &[I], i: usize| v.get(i).copied().unwrap_or(pt(0.));
    trim(
        (0..p.len().max(q.len()))
            .map(|i| {
                let (x, y) = (at(p, i), at(q, i));
                // Equal enclosures come from the same constant only if exact.
                add(x, scale(y, sign))
            })
            .collect(),
    )
}
fn push(out: &mut Terms, t: Term) -> Option<()> {
    if t.k.lo == 0. && t.k.hi == 0. {
        return Some(());
    }
    if let Some(s) = out.iter_mut().find(|s| s.a == t.a && s.p == t.p) {
        s.k = add(s.k, t.k);
    } else {
        out.push(t);
    }
    out.retain(|t| t.k.lo != 0. || t.k.hi != 0.);
    (out.len() <= 48).then_some(())
}
fn product(x: &Terms, y: &Terms) -> Option<Terms> {
    let mut out = vec![];
    for s in x {
        for t in y {
            push(
                &mut out,
                Term {
                    k: mul(s.k, t.k),
                    a: s.a.checked_add(t.a)?,
                    p: combine(&s.p, &t.p, 1.),
                },
            )?;
        }
    }
    Some(out)
}
fn constant(k: I) -> Terms {
    vec![Term { k, a: 0, p: vec![] }]
}
fn times(x: Terms, n: f64) -> Terms {
    x.into_iter()
        .map(|t| Term {
            k: scale(t.k, n),
            ..t
        })
        .collect()
}
/// exp of a polynomial sum. The constant part moves into the coefficient.
fn power(s: Terms, factor: I) -> Option<Terms> {
    let (mut k, mut p) = (pt(1.), vec![pt(0.); 8]);
    for t in s {
        if !t.p.is_empty() || !(0..=8).contains(&t.a) {
            return None;
        }
        let c = mul(t.k, factor);
        if t.a == 0 {
            k = exp(c);
        } else if t.k.lo == t.k.hi {
            p[t.a as usize - 1] = c;
        } else {
            return None;
        }
    }
    Some(vec![Term { k, a: 0, p: trim(p) }])
}
fn terms(e: &Expr, v: &str, ray: I, right: bool) -> Option<Terms> {
    use Expr::*;
    let rec = |e: &Expr| terms(e, v, ray, right);
    let join = |x: Terms, y: Terms| {
        let mut out = x;
        for t in y {
            push(&mut out, t)?;
        }
        Some(out)
    };
    // A bounded factor needs only its range.
    let bounded = || {
        let y = eval(e, v, ray, false).ok()?.value().ok()?;
        (y.ok && y.c[0].lo.is_finite() && y.c[0].hi.is_finite()).then(|| constant(y.c[0]))
    };
    let structured = || -> Option<Terms> {
        Some(match e {
            Var(s) if s == v => vec![Term {
                k: pt(if right { 1. } else { -1. }),
                a: 1,
                p: vec![],
            }],
            Neg(x) => times(rec(x)?, -1.),
            Add(x, y) => join(rec(x)?, rec(y)?)?,
            Sub(x, y) | Equation(x, y) => join(rec(x)?, times(rec(y)?, -1.))?,
            Mul(x, y) => product(&rec(x)?, &rec(y)?)?,
            Div(x, y) => {
                let d = rec(y)?;
                let [d] = d.as_slice() else { return None };
                if has(d.k, 0.) {
                    return None;
                }
                let d = Term {
                    k: inverse(d.k),
                    a: -d.a,
                    p: combine(&[], &d.p, -1.),
                };
                product(&rec(x)?, &vec![d])?
            }
            Pow(x, n) => {
                if let Some(n) = number(n).filter(|n| n.fract() == 0. && (1. ..=24.).contains(n)) {
                    let x = rec(x)?;
                    let mut y = x.clone();
                    for _ in 1..n as usize {
                        y = product(&y, &x)?;
                    }
                    return Some(y);
                }
                let base = eval(x, v, ray, false).ok()?.value().ok()?;
                if !base.flat() || base.c[0].lo <= 0. {
                    return None;
                }
                power(rec(n)?, ln(base.c[0]))?
            }
            Abs(x) => return absolute_sum(x, v, ray, right),
            Call(f, x) => match f.as_str() {
                "abs" => return absolute_sum(x, v, ray, right),
                "exp" => power(rec(x)?, pt(1.))?,
                "sinh" | "cosh" => {
                    let u = rec(x)?;
                    let s = if f == "sinh" { -0.5 } else { 0.5 };
                    join(
                        times(power(u.clone(), pt(1.))?, 0.5),
                        times(power(u, pt(-1.))?, s),
                    )?
                }
                "floor" => join(rec(x)?, constant(iv(-1., 0.)))?,
                "ceil" => join(rec(x)?, constant(iv(0., 1.)))?,
                "round" => join(rec(x)?, constant(iv(-0.5, 0.5)))?,
                _ => return None,
            },
            _ => return None,
        })
    };
    // Structure first: a range would hide decay to zero.
    structured().or_else(bounded)
}
fn absolute_sum(x: &Expr, v: &str, ray: I, right: bool) -> Option<Terms> {
    let u = eval(x, v, ray, false).ok()?.value().ok()?;
    let s = terms(x, v, ray, right)?;
    match sign(u.c[0]) {
        Sign::Plus if u.ok => Some(s),
        Sign::Minus if u.ok => Some(times(s, -1.)),
        _ => None,
    }
}
/// Upper bound of yᵃ exp(p(y)) for y ≥ r when it decreases there.
fn decay(a: i32, p: &[I], r: f64) -> Option<f64> {
    // y g'(y) = a + Σ j pⱼ yʲ must stay negative.
    let mut h = vec![pt(a as f64)];
    h.extend(p.iter().enumerate().map(|(i, &x)| scale(x, (i + 1) as f64)));
    let lead = h.pop()?;
    if lead.hi >= 0. {
        return None;
    }
    let y = pt(r);
    let mut rest = pt(0.);
    let mut top = pt(-lead.hi);
    // Compare after division by yⁿ, which only shrinks the rest.
    for c in h.iter().rev() {
        rest = add(mul(rest, y), pt(c.abs().hi));
        top = mul(top, y);
    }
    if !h.is_empty() && top.lo.partial_cmp(&rest.hi) != Some(std::cmp::Ordering::Greater) {
        return None;
    }
    let mut g = mul(pt(a as f64), ln1(r));
    let mut pow = pt(1.);
    for &c in p {
        pow = mul(pow, y);
        g = add(g, mul(c, pow));
    }
    Some(exp1(g.hi).hi)
}
pub(super) fn dominated(e: &Expr, v: &str, r: f64, right: bool) -> bool {
    let ray = if right {
        iv(r, f64::INFINITY)
    } else {
        iv(f64::NEG_INFINITY, r)
    };
    let Some(s) = terms(e, v, ray, right) else {
        return false;
    };
    s.iter().enumerate().any(|(i, t)| {
        if has(t.k, 0.) {
            return false;
        }
        let mut rest = 0.;
        for (j, u) in s.iter().enumerate() {
            if i == j {
                continue;
            }
            let Some(bound) = decay(u.a - t.a, &combine(&u.p, &t.p, -1.), r.abs()) else {
                return false;
            };
            rest = add(pt(rest), mul(pt(u.k.abs().hi), pt(bound))).hi;
        }
        rest < t.k.lo.abs().min(t.k.hi.abs())
    })
}
