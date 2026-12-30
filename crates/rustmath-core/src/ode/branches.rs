//! First-order equations of higher degree in `y'`: solve for the slope, solve each
//! branch, and keep only families that satisfy the original equation.
use super::*;

const METHOD: &str = "y' için dallara ayırma";

fn div(a: Expr, b: Expr) -> Expr {
    Expr::Div(Box::new(a), Box::new(b))
}
fn mul(a: Expr, b: Expr) -> Expr {
    Expr::Mul(Box::new(a), Box::new(b))
}
fn sub(a: Expr, b: Expr) -> Expr {
    Expr::Sub(Box::new(a), Box::new(b))
}

/// Factors of a product, without exponents.
fn factors(e: Expr, out: &mut Vec<Expr>) {
    match e {
        Expr::Mul(a, b) => {
            factors(*a, out);
            factors(*b, out);
        }
        Expr::Neg(a) => factors(*a, out),
        Expr::Div(a, _) => factors(*a, out),
        Expr::Pow(a, _) => factors(*a, out),
        e => out.push(e),
    }
}

/// Slopes `y' = f(x, y)` of a factor that is linear or quadratic in `y'`.
fn slopes(factor: &Expr, y1: &str) -> Option<Vec<Expr>> {
    let zero = |e: &Expr| simplify(&substitute(e, y1, &Expr::Num(0.0)));
    let first = simplify(&slope_coefficient(factor, y1)?);
    let second = simplify(&slope_coefficient(&first, y1)?);
    if has_var(&second, y1) {
        return None;
    }
    let (b, c) = (zero(&first), zero(factor));
    if second == Expr::Num(0.0) {
        return Some(vec![simplify_ode_expr(&neg_clean(div(c, b)))]);
    }
    // a = second/2, so y' = (-b ± √(b² - 2·second·c)) / second.
    let square = simplify(&crate::poly::expand(&sub(
        mul(b.clone(), b.clone()),
        mul(Expr::Num(2.0), mul(second.clone(), c.clone())),
    )));
    let root = |radicand: Expr| Expr::Call("sqrt".into(), Box::new(radicand));
    if b == Expr::Num(0.0) {
        let r = root(simplify_ode_expr(&neg_clean(div(mul(Expr::Num(2.0), c), second))));
        return Some(vec![r.clone(), neg_clean(r)]);
    }
    let r = root(square);
    Some(vec![
        simplify_ode_expr(&div(sub(r.clone(), b.clone()), second.clone())),
        simplify_ode_expr(&neg_clean(div(add_clean(r, b), second))),
    ])
}

fn values(rhs: &Expr, var: &str, constant: Option<(&str, f64)>) -> Vec<Option<f64>> {
    [-1.21, -0.43, 0.17, 0.62, 1.09, 1.83]
        .iter()
        .map(|&x| {
            let mut env = HashMap::from([(var.to_string(), x)]);
            if let Some((c, v)) = constant {
                env.insert(c.into(), v);
            }
            eval_finite(rhs, &env)
        })
        .collect()
}
fn agree(a: &[Option<f64>], b: &[Option<f64>]) -> bool {
    a.iter().any(Option::is_some)
        && a.iter().zip(b).all(|(a, b)| match (a, b) {
            (Some(a), Some(b)) => (a - b).abs() <= 1e-7 * (1.0 + a.abs()),
            (None, None) => true,
            _ => false,
        })
}

/// Is every sampled member of `other` also a member of `family`?
fn covers(family: &Expr, other: &Expr, c: &str, var: &str) -> bool {
    [0.6, -0.8].iter().all(|&k| {
        let target = values(other, var, Some((c, k)));
        let member = substitute(other, c, &Expr::Num(k));
        let difference = |x: f64| {
            sub(
                substitute(family, var, &Expr::Num(x)),
                Expr::Num(eval_finite(&member, &HashMap::from([(var.to_string(), x)])).unwrap_or(f64::NAN)),
            )
        };
        crate::cas::find_roots(&difference(0.17), c, &HashMap::new())
            .into_iter()
            .take(64)
            .any(|v| agree(&target, &values(family, var, Some((c, v)))))
    })
}

fn solution(func: &str, rhs: Expr, constants: Vec<String>, alternatives: Vec<AlternativeSolution>) -> OdeSolution {
    OdeSolution {
        solution: Expr::Equation(Box::new(Expr::Var(func.into())), Box::new(rhs)),
        method: METHOD.into(),
        constants,
        is_implicit: false,
        alternatives,
    }
}

pub(super) fn solve(residual: &Expr, func: &str, var: &str, ics: &[(f64, usize, f64)]) -> Option<OdeSolution> {
    let y1 = canonical_deriv_var(func, 1);
    let mut parts = vec![];
    factors(crate::algebra::factor_full(residual).unwrap_or_else(|| residual.clone()), &mut parts);
    parts.retain(|p| has_var(p, &y1));
    parts.dedup();
    let branches: Vec<Expr> = parts.iter().map(|p| slopes(p, &y1)).collect::<Option<Vec<_>>>()?.concat();
    if !(2..=6).contains(&branches.len()) {
        return None;
    }
    let c1 = const_name(0);
    let mut families: Vec<Expr> = vec![];
    for slope in &branches {
        let equation = sub(Expr::Var(y1.clone()), slope.clone());
        let general = dsolve_main(&equation, func, var, &[]).ok()?;
        let family = match general.rhs() {
            Some(rhs) => rhs.clone(),
            None => {
                // F(y) + G(x) = C; inverting drops the sign restriction of the branch.
                let Expr::Equation(potential, _) = &general.solution else { return None };
                let (of_x, of_y) = split_additive(potential, var, func)?;
                invert_for_var(&of_y, func, &sub(Expr::Var(c1.clone()), of_x), None, None)?
            }
        };
        let family = simplify_ode_expr(&family);
        if !verify_explicit_solution(residual, &family, func, var, 1, std::slice::from_ref(&c1), &[]) {
            return None;
        }
        if !families.iter().any(|f| covers(f, &family, &c1, var)) {
            families.push(family);
        }
    }
    if ics.is_empty() {
        let mut rest = families.into_iter();
        let main = rest.next()?;
        let alternatives = rest
            .map(|y| AlternativeSolution {
                solution: Expr::Equation(Box::new(Expr::Var(func.into())), Box::new(y)),
                condition: None,
            })
            .collect();
        return Some(solution(func, main, vec![c1], alternatives));
    }
    let &(x0, _, y0) = ics.iter().find(|ic| ic.1 == 0)?;
    let mut found: Vec<Expr> = vec![];
    for family in &families {
        let start = simplify(&sub(substitute(family, var, &Expr::Num(x0)), Expr::Num(y0)));
        let mut roots = crate::cas::find_roots(&start, &c1, &HashMap::new());
        roots.sort_by(|a, b| a.abs().total_cmp(&b.abs()));
        for value in roots.into_iter().take(16) {
            let y = simplify_ode_expr(&substitute(family, &c1, &nice_f64_to_expr(value)));
            if verify_explicit_solution(residual, &y, func, var, 1, &[], ics)
                && !found.iter().any(|f| agree(&values(f, var, None), &values(&y, var, None)))
            {
                found.push(y);
            }
        }
    }
    let mut rest = found.into_iter();
    let main = rest.next()?;
    let alternatives = rest
        .map(|y| AlternativeSolution {
            solution: Expr::Equation(Box::new(Expr::Var(func.into())), Box::new(y)),
            condition: None,
        })
        .collect();
    Some(solution(func, main, vec![], alternatives))
}
