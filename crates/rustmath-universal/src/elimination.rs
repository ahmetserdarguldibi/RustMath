//! A real solution set in rational univariate representation. Gröbner relations
//! give necessity; polynomial remainders establish sufficiency independently.
use super::*;
use rm::{
    Rational as R,
    poly::{MultiPoly as M, UniPoly as P},
};
fn int(k: i128) -> R {
    R::from_int(k)
}

// Read either h(t), or c*x + h(t) with c a nonzero constant.
fn relation(g: &M, t: &str, x: Option<&str>) -> Option<P> {
    let mut c = None;
    let mut coeff = vec![int(0); 33];
    for (mon, &r) in &g.terms {
        if let Some(v) = x
            && mon.len() == 1
            && mon.get(v) == Some(&1)
        {
            c = Some(r);
            continue;
        }
        if mon.keys().any(|v| v != t) {
            return None;
        }
        *coeff.get_mut(mon.get(t).copied().unwrap_or(0) as usize)? = r;
    }
    let p = P::from_coeffs(coeff);
    if x.is_some() {
        p.scale((int(-1) / c?)?)
    } else {
        Some(p)
    }
}
fn vanishes(g: &M, map: &BTreeMap<String, P>, p: &P) -> Option<bool> {
    let mut sum = P::zero();
    for (mon, &r) in &g.terms {
        let mut term = P::constant(r);
        for (v, &d) in mon {
            for _ in 0..d {
                term = term.mul(map.get(v)?)?.div_rem(p)?.1;
            }
        }
        sum = sum.add(&term)?;
    }
    Some(sum.is_zero())
}
/// The square-free part of a univariate polynomial with a repeated factor.
fn simple_part(g: &M, v: &str) -> Option<M> {
    let p = relation(g, v, None)?;
    if p.degree() < 2 {
        return None;
    }
    let gcd = p.gcd(&p.derivative()?)?;
    let (simple, rem) = p.div_rem(&gcd)?;
    if gcd.degree() == 0 || !rem.is_zero() {
        return None;
    }
    let mut h = M::zero();
    for (i, &c) in simple.coeffs.iter().enumerate() {
        if !c.is_zero() {
            h = h.add(&M::constant(c).mul(&M::var(v).pow(i as u32)?)?)?;
        }
    }
    Some(h)
}
/// Add the square-free elimination polynomial of every coordinate. The zeros
/// stay the same and the ideal becomes radical (Seidenberg), so multiple
/// solutions no longer block the coordinate relations.
fn radical(system: &[M], vars: &[String]) -> Option<Vec<M>> {
    let mut out = system.to_vec();
    let mut changed = false;
    for v in vars {
        let mut order: Vec<_> = vars.iter().filter(|w| *w != v).cloned().collect();
        order.push(v.clone());
        let basis = rm::groebner::groebner_basis(system, &order)?;
        let g = basis
            .iter()
            .find(|g| relation(g, v, None).is_some_and(|p| p.degree() > 0))?;
        if let Some(h) = simple_part(g, v) {
            out.push(h);
            changed = true;
        }
    }
    changed.then_some(out)
}
/// Exact rational coordinates near `point`, accepted only if every equation holds exactly.
fn rational_point(point: &HashMap<String, f64>, polys: &[M]) -> Option<BTreeMap<String, R>> {
    let exact = point
        .iter()
        .map(|(v, &x)| {
            (1..=1000)
                .map(|d| ((x * d as f64).round(), d))
                .find(|(n, d)| {
                    n.abs() < 1e15 && (x - n / *d as f64).abs() <= 1e-9 * (1. + x.abs())
                })
                .and_then(|(n, d)| Some((v.clone(), R::new(n as i128, d)?)))
        })
        .collect::<Option<BTreeMap<_, _>>>()?;
    polys
        .iter()
        .all(|g| zero_at(g, &exact) == Some(true))
        .then_some(exact)
}
/// Every real solution when all real roots of each elimination polynomial are
/// rational: a solution must lie in the product of the root lists, and each
/// tuple is tested exactly.
fn rational_grid(polys: &[M], vars: &[String]) -> Option<Vec<BTreeMap<String, R>>> {
    let mut grid = vec![BTreeMap::new()];
    for v in vars {
        let mut order: Vec<_> = vars.iter().filter(|w| *w != v).cloned().collect();
        order.push(v.clone());
        let p = rm::groebner::groebner_basis(polys, &order)?
            .iter()
            .filter_map(|g| relation(g, v, None))
            .find(|p| p.degree() > 0)?;
        let mut roots = p.rational_roots();
        roots.sort();
        roots.dedup();
        if exact::isolate(&p, None)?.len() != roots.len() {
            return None;
        }
        if grid.len() * roots.len() > 20_000 {
            return None;
        }
        grid = grid
            .into_iter()
            .flat_map(|row: BTreeMap<String, R>| {
                roots.iter().map(move |&r| {
                    let mut row = row.clone();
                    row.insert(v.clone(), r);
                    row
                })
            })
            .collect();
    }
    let mut rows = vec![];
    'rows: for row in grid {
        for g in polys {
            // Overflow leaves the tuple undecided, so the list cannot be complete.
            if !zero_at(g, &row)? {
                continue 'rows;
            }
        }
        rows.push(row);
    }
    Some(rows)
}
fn zero_at(g: &M, point: &BTreeMap<String, R>) -> Option<bool> {
    g.terms
        .iter()
        .try_fold(int(0), |sum, (mon, &c)| {
            let term = mon
                .iter()
                .try_fold(c, |t, (v, &d)| t * point.get(v)?.pow_i32(d as i32)?)?;
            sum + term
        })
        .map(|x| x.is_zero())
}
/// Newton steps that remove cancellation in the coordinate polynomials.
/// The certificate is the isolating interval, so only small moves are allowed.
fn polish(point: &mut HashMap<String, f64>, vars: &[String], polys: &[M]) {
    let f: Vec<_> = polys.iter().map(M::to_expr).collect();
    let names: Vec<_> = vars.iter().map(String::as_str).collect();
    let Ok(jac) = rm::calculus::jacobian(&f, &names) else {
        return;
    };
    let start: Vec<_> = vars.iter().map(|v| point[v]).collect();
    let env = |x: &[f64]| vars.iter().cloned().zip(x.iter().copied()).collect::<HashMap<_, _>>();
    let eval = |x: &[f64]| {
        let p = env(x);
        f.iter().map(|e| rm::eval(e, &p).unwrap_or(f64::NAN)).collect::<Vec<_>>()
    };
    let derivative = |x: &[f64]| {
        let p = env(x);
        jac.iter()
            .map(|r| r.iter().map(|e| rm::eval(e, &p).ok()).collect::<Option<Vec<_>>>())
            .collect::<Option<Vec<_>>>()
    };
    if let Ok(ans) = rm::solvers::solve_trust_region(eval, derivative, &start, 1e-15, 1e-15, 4)
        && ans.x.iter().zip(&start).all(|(x, s)| (x - s).abs() <= 1e-7 * (1. + s.abs()))
    {
        point.extend(vars.iter().cloned().zip(ans.x));
    }
}
fn empty(a: &mut Answer) {
    a.step("Eleme polinomu gerçel çözüm olasılığını dışladı");
    a.success("∅".into(), Evidence::Exact);
    a.status = Status::NoSolution;
}
pub(super) fn complete(polys: &[M], vars: &[String], es: &[Expr], a: &mut Answer) -> Option<()> {
    solve(polys, vars, es, None, a)
}
pub(super) fn bounded(
    es: &[Expr],
    vars: &[String],
    region: &[rm::interval::Interval],
    a: &mut Answer,
) -> Option<()> {
    let polys = es
        .iter()
        .map(|e| {
            let Expr::Equation(l, r) = e else { return None };
            M::from_expr(l)?.sub(&M::from_expr(r)?)
        })
        .collect::<Option<Vec<_>>>()?;
    solve(&polys, vars, es, Some(region), a)
}
fn solve(
    polys: &[M],
    vars: &[String],
    es: &[Expr],
    bounds: Option<&[rm::interval::Interval]>,
    a: &mut Answer,
) -> Option<()> {
    if polys.len() < vars.len() || polys.iter().map(|p| p.terms.len()).sum::<usize>() > 128 {
        return None;
    }
    // A univariate generator may be replaced by its square-free part
    // without changing its zeros, including at a singular intersection.
    let mut reduced = polys.to_vec();
    for g in &mut reduced {
        if let Some(h) = vars.iter().find_map(|v| simple_part(g, v)) {
            *g = h;
        }
    }
    let mut aux = "u".to_string();
    while vars.contains(&aux) {
        aux.push('u')
    }
    // A single coordinate may not distinguish solutions. In that case
    // introduce t=x+αy+α²z+... and require an inverse for every coordinate.
    let mut finite = false;
    let mut gridded = false;
    let mut overflow = usize::MAX;
    let weights = [0_i128, 2, 3, 5];
    for (round, alpha) in [(0_usize, weights), (1, weights)]
        .into_iter()
        .flat_map(|(r, w)| w.map(|x| (r, x)))
    {
        if round == 1 && alpha == 0 {
            // Without any elimination polynomial there may be infinitely many solutions.
            if !finite {
                return None;
            }
            reduced = radical(&reduced, vars)?;
        }
        if round == 0
            && alpha != 0
            && bounds.is_none()
            && !std::mem::replace(&mut gridded, true)
            && let Some(rows) = rational_grid(polys, vars)
        {
            a.step(format!(
                "Her bilinmeyenin eleme polinomunun gerçel kökleri rasyonel. Kök birleşimleri özgün denklemlerde tam kesirlerle sınandı: {} çözüm.",
                rows.len()
            ));
            a.variables = vars.to_vec();
            if rows.is_empty() {
                empty(a);
                return Some(());
            }
            a.components = rows
                .iter()
                .map(|r| vars.iter().map(|v| r[v].to_string()).collect())
                .collect();
            let text = a.components.iter().map(|r| format!("({})", r.join(", ")));
            let text = format!("({}) = {}", vars.join(", "), text.collect::<Vec<_>>().join("; "));
            a.success(text, Evidence::Exact);
            return Some(());
        }
        if round == overflow {
            continue;
        }
        let mut system = reduced.clone();
        let mut order = vars.to_vec();
        if alpha != 0 {
            if vars.len() > 4 {
                continue;
            }
            let mut link = M::var(&aux);
            for (i, v) in vars.iter().enumerate() {
                link = link.sub(&M::constant(int(alpha.pow(i as u32))).mul(&M::var(v))?)?;
            }
            system.push(link);
            order.push(aux.clone());
        }
        let t = order.last()?;
        let Some(basis) = rm::groebner::groebner_basis(&system, &order) else {
            if round == 0 && alpha == 0 {
                return None;
            }
            // Other weights would meet the same coefficient limit.
            overflow = round;
            continue;
        };
        let Some(p) = basis
            .iter()
            .filter_map(|g| relation(g, t, None))
            .find(|p| !p.is_zero())
        else {
            continue;
        };
        if p.degree() == 0 {
            empty(a);
            return Some(());
        }
        finite = true;
        let mut map = BTreeMap::from([(t.clone(), P::var())]);
        for v in vars.iter().filter(|v| *v != t) {
            if let Some(poly) = basis.iter().find_map(|g| relation(g, t, Some(v))) {
                map.insert(v.clone(), poly);
            }
        }
        if map.len() != order.len() {
            continue;
        }
        let gcd = p.gcd(&p.derivative()?)?;
        let (square, rem) = p.div_rem(&gcd)?;
        if !rem.is_zero()
            || !system
                .iter()
                .chain(polys)
                .all(|g| vanishes(g, &map, &square) == Some(true))
        {
            continue;
        }
        let intervals = exact::isolate(&square, None)?;
        if intervals.is_empty() {
            empty(a);
            return Some(());
        }
        let roots = exact::refine(&square, &intervals)?;
        let mut rows = Vec::new();
        let mut enclosures = vec![];
        for (i, (value, _)) in roots.into_iter().enumerate() {
            let mut point: HashMap<_, _> = vars
                .iter()
                .map(|v| (v.clone(), map[v].eval_f64(value)))
                .collect();
            if let Some(region) = bounds {
                // Only compare the exact coordinates directly to machine
                // bounds when every coordinate is exactly representable.
                let (l, h) = intervals[i];
                if l != h {
                    return None;
                }
                let mut row = vec![];
                for v in vars {
                    let coord = map[v].eval_rational(l)?;
                    if coord.num.unsigned_abs() > (1u128 << 53)
                        || !(coord.den as u128).is_power_of_two()
                    {
                        return None;
                    }
                    let x = coord.to_f64();
                    point.insert(v.clone(), x);
                    row.push([x, x]);
                }
                if row.iter().zip(region).any(|(x, b)| !b.contains(x[0])) {
                    continue;
                }
                enclosures.push(row);
            }
            if point.values().any(|x| !x.is_finite()) {
                return None;
            }
            if bounds.is_none() {
                match rational_point(&point, polys) {
                    Some(exact) => {
                        point.extend(exact.into_iter().map(|(v, x)| (v, x.to_f64())));
                    }
                    None => polish(&mut point, vars, polys),
                }
            }
            for e in es {
                let Expr::Equation(l, r) = e else { return None };
                let (y, z) = (rm::eval(l, &point).ok()?, rm::eval(r, &point).ok()?);
                if !y.is_finite()
                    || !z.is_finite()
                    || (y - z).abs() > 1e-9 * (1. + y.abs().max(z.abs()))
                {
                    return None;
                }
            }
            let row = vars
                .iter()
                .map(|v| point[v].to_string())
                .collect::<Vec<_>>();
            if rows.contains(&row) {
                return None;
            }
            rows.push(row);
        }
        a.step(format!("Gröbner elemesi: {} = 0", tex(&square.to_expr(t))));
        for v in vars.iter().filter(|v| *v != t) {
            a.step(format!("{v} = {}", tex(&map[v].to_expr(t))));
        }
        a.step(format!(
            "Tüm denklemlerin polinom kalanları sıfır. Sturm ile {} ayrı gerçel çözüm.",
            rows.len()
        ));
        a.step(format!(
            "{t} aralıkları: {}",
            intervals
                .iter()
                .map(|(l, h)| format!("[{l},{h}]"))
                .collect::<Vec<_>>()
                .join(", ")
        ));
        a.variables = vars.to_vec();
        if rows.is_empty() {
            a.success("∅".into(), Evidence::Exact);
            a.status = Status::NoSolution;
            return Some(());
        }
        a.solution_boxes = enclosures;
        a.components = rows;
        a.success(
            format!(
                "({}) ≈ {}",
                vars.join(", "),
                a.components
                    .iter()
                    .map(|r| format!("({})", r.join(", ")))
                    .collect::<Vec<_>>()
                    .join("; ")
            ),
            Evidence::Certified,
        );
        return Some(());
    }
    None
}
