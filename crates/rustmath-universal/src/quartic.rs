//! Real and complex solution formulas for cubics and quartics with symbolic
//! coefficients. Every case carries the condition under which it holds.
use super::*;
use rm::{Rational as R, poly::MultiPoly as M};

/// Names for auxiliary quantities that do not collide with the equation.
struct Names(BTreeSet<String>);
impl Names {
    fn fresh(&mut self, base: &str) -> String {
        let taken = |s: &str| self.0.contains(s);
        let mut name = base.to_string();
        let mut k = 0;
        while taken(&name) {
            name = format!("{base}_{{{k}}}");
            k += 1;
        }
        self.0.insert(name.clone());
        name
    }
}
fn int(n: i128) -> M {
    let mut p = M::zero();
    if n != 0 {
        p.terms.insert(BTreeMap::new(), R::from_int(n));
    }
    p
}
fn constant(p: &M) -> Option<R> {
    match p.terms.len() {
        0 => Some(R::from_int(0)),
        1 => p.terms.get(&BTreeMap::new()).copied(),
        _ => None,
    }
}
/// Σ kᵢ Π fᵢⱼ
fn sum(terms: &[(i128, &[&M])]) -> Option<M> {
    terms.iter().try_fold(M::zero(), |s, (k, fs)| {
        s.add(&fs.iter().try_fold(int(*k), |p, f| p.mul(f))?)
    })
}
fn divide(p: &M, r: R) -> Option<M> {
    let mut out = M::zero();
    for (m, k) in &p.terms {
        out.terms.insert(m.clone(), (*k / r)?);
    }
    Some(out)
}
fn frac(n: &M, d: &M) -> Option<String> {
    if n.terms.is_empty() {
        return Some("0".into());
    }
    let (n, d) = &reduce(n, d)?;
    if let Some(k) = constant(d) {
        return Some(tex(&divide(n, k)?.to_expr()));
    }
    Some(format!(r"\frac{{{}}}{{{}}}", tex(&n.to_expr()), tex(&d.to_expr())))
}
/// Cancel the common monomial and integer content. The denominator is a power
/// of the leading coefficient, which is nonzero in this case.
fn reduce(n: &M, d: &M) -> Option<(M, M)> {
    let all = || n.terms.iter().chain(&d.terms);
    let mut common = d.terms.keys().next()?.clone();
    let mut content = 0i128;
    for (m, k) in all() {
        common.retain(|v, e| {
            *e = (*e).min(m.get(v).copied().unwrap_or(0));
            *e > 0
        });
        let (mut a, mut b) = (content, if k.is_integer() { k.num.checked_abs()? } else { 1 });
        while b != 0 {
            (a, b) = (b, a % b);
        }
        content = a;
    }
    let cut = |p: &M| -> Option<M> {
        let mut out = M::zero();
        for (m, k) in &p.terms {
            let mut m = m.clone();
            for (v, e) in &common {
                let left = m.get(v)? - e;
                if left == 0 {
                    m.remove(v);
                } else {
                    m.insert(v.clone(), left);
                }
            }
            out.terms.insert(m, (*k / R::from_int(content))?);
        }
        Some(out)
    };
    Some((cut(n)?, cut(d)?))
}
/// `-shift` as a suffix, empty when it vanishes.
fn minus(shift: &str) -> String {
    if shift == "0" {
        String::new()
    } else {
        format!(r"-\left({shift}\right)")
    }
}
/// The largest real root of t³+pt+q when Δ<0, and the simple one otherwise.
fn trigonometric(p: &str, q: &str, k: &str) -> String {
    let turn = if k.is_empty() {
        String::new()
    } else {
        format!(r"-\frac{{2\pi {k}}}{{3}}")
    };
    format!(
        r"2\sqrt{{-\frac{{{p}}}{{3}}}}\cos\left(\frac{{1}}{{3}}\arccos\left(\frac{{3{q}}}{{2{p}}}\sqrt{{-\frac{{3}}{{{p}}}}}\right){turn}\right)"
    )
}
fn cardano(q: &str, d: &str) -> String {
    format!(
        r"\sqrt[3]{{-\frac{{{q}}}{{2}}+\sqrt{{{d}}}}}+\sqrt[3]{{-\frac{{{q}}}{{2}}-\sqrt{{{d}}}}}"
    )
}
/// Cases for c₃x³+c₂x²+c₁x+c₀ with c₃ ≠ 0.
pub(super) fn cubic(c: &[M], x: &str, guard: &str, q: &Request, used: BTreeSet<String>) -> Option<Vec<String>> {
    let [d, c, b, a] = c else { return None };
    let mut names = Names(used);
    let (p, r, delta) = (names.fresh("p"), names.fresh("q"), names.fresh(r"\Delta"));
    let a2 = a.mul(a)?;
    let pn = sum(&[(3, &[a, c]), (-1, &[b, b])])?;
    let qn = sum(&[(2, &[b, b, b]), (-9, &[a, b, c]), (27, &[a, a, d])])?;
    let shift = minus(&frac(b, &a.mul(&int(3))?)?);
    let mut rows = vec![format!(
        r"{guard}{p}={},\ {r}={},\ {delta}=\frac{{{r}^2}}{{4}}+\frac{{{p}^3}}{{27}}",
        frac(&pn, &a2.mul(&int(3))?)?,
        frac(&qn, &a2.mul(a)?.mul(&int(27))?)?
    )];
    if q.domain == Domain::Complex {
        let (w, k, u) = (names.fresh(r"\omega"), names.fresh("k"), names.fresh("u"));
        rows.push(format!(r"{guard}{w}=\exp\left(\frac{{2\pi i}}{{3}}\right),\ {k}\in\{{0,1,2\}}"));
        rows.push(format!(r"{guard}{p}=0,\ {u}^3=-{r}:\ {x}={w}^{{{k}}}{u}{shift}"));
        rows.push(format!(
            r"{guard}{p}\ne 0,\ {u}^3=-\frac{{{r}}}{{2}}+\sqrt{{{delta}}}:\ {x}={w}^{{{k}}}{u}-\frac{{{p}}}{{3{w}^{{{k}}}{u}}}{shift}"
        ));
        return Some(rows);
    }
    rows.push(format!(r"{guard}{delta}>0:\ {x}={}{shift}", cardano(&r, &delta)));
    rows.push(format!(
        r"{guard}{delta}=0,\ {p}\ne 0:\ {x}=\frac{{3{r}}}{{{p}}}{shift},\ {x}=-\frac{{3{r}}}{{2{p}}}{shift}"
    ));
    let rest = if shift.is_empty() { "0" } else { &shift };
    rows.push(format!(r"{guard}{delta}=0,\ {p}=0:\ {x}={rest}"));
    let k = names.fresh("k");
    rows.push(format!(
        r"{guard}{delta}<0:\ {x}={}{shift},\ {k}\in\{{0,1,2\}}",
        trigonometric(&p, &r, &k)
    ));
    Some(rows)
}
/// Cases for c₄x⁴+…+c₀ with c₄ ≠ 0, by Ferrari's resolvent.
pub(super) fn quartic(c: &[M], x: &str, guard: &str, q: &Request, used: BTreeSet<String>) -> Option<Vec<String>> {
    let [e, d, c, b, a] = c else { return None };
    let mut names = Names(used);
    let [p, s, r] = ["P", "Q", "R"].map(|n| names.fresh(n));
    let a2 = a.mul(a)?;
    let a3 = a2.mul(a)?;
    let pn = sum(&[(8, &[a, c]), (-3, &[b, b])])?;
    let sn = sum(&[(1, &[b, b, b]), (-4, &[a, b, c]), (8, &[a, a, d])])?;
    let rn = sum(&[
        (-3, &[b, b, b, b]),
        (256, &[a, a, a, e]),
        (-64, &[a, a, b, d]),
        (16, &[a, b, b, c]),
    ])?;
    let shift = minus(&frac(b, &a.mul(&int(4))?)?);
    let real = q.domain != Domain::Complex;
    let mut rows = vec![format!(
        r"{guard}{p}={},\ {s}={},\ {r}={}",
        frac(&pn, &a2.mul(&int(8))?)?,
        frac(&sn, &a3.mul(&int(8))?)?,
        frac(&rn, &a3.mul(a)?.mul(&int(256))?)?
    )];
    let known = constant(&sn).map(|k| k.is_zero());
    if known != Some(false) {
        let z = names.fresh("z");
        let lead = if known.is_none() { format!(r"{s}=0,\ ") } else { String::new() };
        let roots = format!(r"{z}=\frac{{-{p}\pm\sqrt{{{p}^2-4{r}}}}}{{2}}");
        rows.push(if real {
            format!(r"{guard}{lead}{p}^2-4{r}\ge 0,\ {roots}\ge 0:\ {x}=\pm\sqrt{{{z}}}{shift}")
        } else {
            format!(r"{guard}{lead}{roots}:\ {x}=\pm\sqrt{{{z}}}{shift}")
        });
        if real {
            rows.push(format!(
                r"{guard}{lead}{p}^2-4{r}<0\ \lor\ {z}<0:\ \emptyset"
            ));
        }
    }
    if known != Some(true) {
        let lead = if known.is_none() { format!(r"{s}\ne 0,\ ") } else { String::new() };
        let (m, sign) = (names.fresh("m"), names.fresh(r"\sigma"));
        if real {
            let (u, v, delta) = (names.fresh("p"), names.fresh("q"), names.fresh(r"\Delta"));
            rows.push(format!(
                r"{guard}{lead}{u}=-\frac{{{p}^2}}{{12}}-{r},\ {v}=-\frac{{{p}^3}}{{108}}+\frac{{{p}{r}}}{{3}}-\frac{{{s}^2}}{{8}},\ {delta}=\frac{{{v}^2}}{{4}}+\frac{{{u}^3}}{{27}}"
            ));
            rows.push(format!(
                r"{guard}{lead}{delta}\ge 0:\ {m}={}-\frac{{{p}}}{{3}}",
                cardano(&v, &delta)
            ));
            rows.push(format!(
                r"{guard}{lead}{delta}<0:\ {m}={}-\frac{{{p}}}{{3}}",
                trigonometric(&u, &v, "")
            ));
        } else {
            rows.push(format!(
                r"{guard}{lead}{m}^3+{p}{m}^2+\left(\frac{{{p}^2}}{{4}}-{r}\right){m}-\frac{{{s}^2}}{{8}}=0,\ {m}\ne 0"
            ));
        }
        let t = names.fresh("T");
        rows.push(format!(
            r"{guard}{lead}{sign}\in\{{-1,1\}},\ {t}=-2{p}-2{m}-{sign}\frac{{\sqrt{{2}}{s}}}{{\sqrt{{{m}}}}}"
        ));
        let head = if real { format!(r"{t}\ge 0:\ ") } else { String::new() };
        rows.push(format!(
            r"{guard}{lead}{head}{x}=\frac{{{sign}\sqrt{{2{m}}}\pm\sqrt{{{t}}}}}{{2}}{shift}"
        ));
        if real {
            rows.push(format!(r"{guard}{lead}{t}<0:\ \emptyset"));
        }
    }
    Some(rows)
}
