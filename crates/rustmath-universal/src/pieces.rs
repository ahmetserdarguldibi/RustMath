//! Equations with floor, ceil or round of an affine argument.
//!
//! Between two consecutive jumps every step function is a constant, so each
//! open piece is an ordinary equation. Jumps are checked on their own.
use super::*;
use rm::{BigRational, Rational as R, poly::UniPoly};

const LIMIT: usize = 2000;

fn is_step(f: &str) -> bool {
    matches!(f, "floor" | "ceil" | "round")
}
fn calls(e: &Expr, v: &str, out: &mut Vec<(String, Expr, UniPoly)>) -> Option<()> {
    use Expr::*;
    match e {
        Num(_) | ExactInt(_) | Var(_) => Some(()),
        Neg(a) | Abs(a) => calls(a, v, out),
        Add(a, b) | Sub(a, b) | Mul(a, b) | Div(a, b) | Pow(a, b) => {
            calls(a, v, out)?;
            calls(b, v, out)
        }
        Call(f, a) if is_step(f) => {
            let p = UniPoly::from_expr(a, v)?;
            if p.degree() > 1 {
                return None;
            }
            if !out.iter().any(|(g, b, _)| g == f && b == a.as_ref()) {
                out.push((f.clone(), a.as_ref().clone(), p));
            }
            Some(())
        }
        Call(_, a) => calls(a, v, out),
        _ => None,
    }
}
/// Replace each step function by its value at `x`.
fn freeze(e: &Expr, steps: &[(String, Expr, UniPoly)], x: R) -> Option<Expr> {
    use Expr::*;
    let rec = |e: &Expr| freeze(e, steps, x).map(Box::new);
    Some(match e {
        Neg(a) => Neg(rec(a)?),
        Abs(a) => Abs(rec(a)?),
        Add(a, b) => Add(rec(a)?, rec(b)?),
        Sub(a, b) => Sub(rec(a)?, rec(b)?),
        Mul(a, b) => Mul(rec(a)?, rec(b)?),
        Div(a, b) => Div(rec(a)?, rec(b)?),
        Pow(a, b) => Pow(rec(a)?, rec(b)?),
        Call(f, a) if is_step(f) => {
            let (_, _, p) = steps.iter().find(|(g, b, _)| g == f && b == a.as_ref())?;
            let u = p.eval_rational(x)?;
            let n = match f.as_str() {
                "floor" => u.floor(),
                "ceil" => u.ceil()?,
                _ => u.round_half_away()?,
            };
            if n.abs() > 1 << 50 {
                return None;
            }
            Num(n as f64)
        }
        Call(f, a) => Call(f.clone(), rec(a)?),
        other => other.clone(),
    })
}
/// Does the equation hold at the rational `x`? `None` when undecided.
fn holds(e: &Expr, v: &str, x: R) -> Option<bool> {
    if let Some(y) = rm::eval_exact_big_rational(
        e,
        &HashMap::from([(v.to_string(), BigRational::from_rational(x))]),
    ) {
        return Some(y.is_zero());
    }
    complete::vanishes(e, v, x.to_f64(), R::from_f64_exact(x.to_f64()) == Some(x))
}

pub(super) fn solve(e: &Expr, q: &Request, a: &mut Answer) -> Option<()> {
    let v = a.variable.clone();
    if q.domain != Domain::Real || q.assumptions.contains_key(&v) {
        return None;
    }
    let mut steps = vec![];
    calls(e, &v, &mut steps)?;
    if steps.is_empty() {
        return None;
    }
    let ([lo, hi], tails) = match q.bounds {
        Some(b) if b[0] < b[1] && b[0].is_finite() && b[1].is_finite() => (b, vec![]),
        Some(_) => return None,
        None => complete::span(e, &v)?,
    };
    let (l, h) = (R::from_f64_exact(lo)?, R::from_f64_exact(hi)?);
    let mut cuts = vec![l, h];
    for (f, _, p) in &steps {
        if p.degree() == 0 {
            continue;
        }
        let (b, m) = (p.coeffs[0], p.coeffs[1]);
        let (s, t) = (p.eval_rational(l)?, p.eval_rational(h)?);
        let (s, t) = (s.min(t), s.max(t));
        let shift = if f == "round" { R::new(1, 2)? } else { R::from_int(0) };
        let (first, last) = ((s - shift)?.ceil()?, (t - shift)?.floor());
        if last.checked_sub(first)? > LIMIT as i128 {
            return None;
        }
        for k in first..=last {
            let x = (((R::from_int(k) + shift)? - b)? / m)?;
            if l < x && x < h {
                cuts.push(x);
            }
        }
    }
    cuts.sort();
    cuts.dedup();
    if cuts.len() > LIMIT {
        return None;
    }
    // Whole open pieces, and isolated points with an exact value if known.
    let mut points: Vec<(f64, Option<R>)> = vec![];
    let mut spans: Vec<(R, bool, R, bool)> = vec![];
    let mut exact = true;
    for (i, &x) in cuts.iter().enumerate() {
        let at = holds(&freeze(e, &steps, x)?, &v, x)?;
        if at {
            match spans.last_mut() {
                Some(s) if s.2 == x => s.3 = true,
                _ => points.push((x.to_f64(), Some(x))),
            }
        }
        let Some(&y) = cuts.get(i + 1) else { break };
        let mid = ((x + y)? / R::from_int(2))?;
        let g = freeze(e, &steps, mid)?;
        if let Some(p) = exact::univariate(&g, &v) {
            if p.is_zero() {
                if at {
                    if spans.last().is_none_or(|s| s.2 != x) {
                        points.pop();
                        spans.push((x, true, y, false));
                    } else if let Some(s) = spans.last_mut() {
                        s.2 = y;
                        s.3 = false;
                    }
                } else {
                    spans.push((x, false, y, false));
                }
                continue;
            }
            if p.degree() == 0 {
                continue;
            }
            if p.degree() == 1 {
                let r = ((-p.coeffs[0]) / p.coeffs[1])?;
                if x < r && r < y {
                    points.push((r.to_f64(), Some(r)));
                }
                continue;
            }
        }
        let (s, t) = (x.to_f64(), y.to_f64());
        let pad = 1e-9 * (1. + s.abs().max(t.abs()));
        for f in complete::prove(&g, &v, Some([s - pad, t + pad]))?.roots {
            let m = f.lo.midpoint(f.hi);
            let value = f.exact.then(|| R::from_f64_exact(m)).flatten();
            if let Some(r) = value {
                if x < r && r < y {
                    points.push((m, Some(r)));
                }
                continue;
            }
            let near = |c: f64| f.hi >= c.next_down() && f.lo <= c.next_up();
            if near(s) || near(t) {
                // The root of the frozen equation is the jump itself.
                if holds(&g, &v, if near(s) { x } else { y })? {
                    continue;
                }
                return None;
            }
            if s < f.lo && f.hi < t {
                exact = false;
                points.push((m, None));
            }
        }
    }
    a.trace.extend(tails);
    a.step(format!(
        "Basamak fonksiyonları {} sıçrama noktasında ayrıldı, her aralıkta sabit alındı",
        cuts.len().saturating_sub(2)
    ));
    let evidence = if exact {
        Evidence::Exact
    } else {
        Evidence::Certified
    };
    if points.is_empty() && spans.is_empty() {
        a.step("Hiçbir aralıkta ve sıçrama noktasında çözüm yok");
        a.success("∅".into(), Evidence::Certified);
        a.status = Status::NoSolution;
        return Some(());
    }
    if spans.is_empty() {
        for (re, r) in points {
            a.roots.push(Root {
                re,
                im: 0.,
                exact: r.map(|r| r.to_string()),
                residual: verification::residual(e, &v, rm::Complex::from_real(re)).unwrap_or(0.),
            });
        }
        roots::finish(a, evidence);
        return Some(());
    }
    let mut parts: Vec<_> = spans
        .iter()
        .map(|(l, i, h, j)| {
            let (o, c) = (if *i { '[' } else { '(' }, if *j { ']' } else { ')' });
            format!("{o}{l}, {h}{c}")
        })
        .collect();
    if !points.is_empty() {
        let p: Vec<_> = points
            .iter()
            .map(|(x, r)| r.map_or(x.to_string(), |r| r.to_string()))
            .collect();
        parts.push(format!("{{{}}}", p.join(", ")));
    }
    a.success(format!("{v} ∈ {}", parts.join(" ∪ ")), evidence);
    Some(())
}
