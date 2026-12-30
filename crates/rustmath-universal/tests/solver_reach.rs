//! Systems, differential equations, complete root sets and parametric equations
//! that earlier versions left open. Reference values come from SymPy, mpmath or
//! direct substitution.
use rustmath_universal::{Answer, Evidence, Status, solve};

fn ok(s: &str) -> Answer {
    let a = solve(s);
    assert_eq!(a.status, Status::Solved, "{s}: {a:?}");
    a
}
fn rows(a: &Answer) -> Vec<Vec<f64>> {
    let mut rows: Vec<Vec<f64>> = a
        .components
        .iter()
        .map(|r| r.iter().map(|x| x.parse().unwrap()).collect())
        .collect();
    rows.sort_by(|a, b| a.partial_cmp(b).unwrap());
    rows
}
fn number(a: &Answer, key: &str) -> f64 {
    a.assignments[key].parse().unwrap()
}

#[test]
fn symmetric_systems() {
    let a = ok("x*y*z=6;x+y+z=6;x*y+y*z+z*x=11");
    assert_eq!(a.evidence, Evidence::Exact);
    assert_eq!(
        rows(&a),
        [[1., 2., 3.], [1., 3., 2.], [2., 1., 3.], [2., 3., 1.], [3., 1., 2.], [3., 2., 1.]]
    );
    let a = ok("x+y+z+w=10;x*y*z*w=24;x*y+x*z+x*w+y*z+y*w+z*w=35;x*y*z+x*y*w+x*z*w+y*z*w=50");
    assert_eq!(a.components.len(), 24);
    // e1=2, e2=5/3, e3=1: the cubic has one real root, so no real triple.
    let a = solve("x^3+y^3+z^3=1;x+y+z=2;x*y*z=1");
    assert_eq!(a.status, Status::NoSolution, "{a:?}");
}
#[test]
fn multiple_solutions_do_not_hide_others() {
    let r = rows(&ok("x^2+y+z=1;x+y^2+z=1;x+y+z^2=1"));
    let s = 2_f64.sqrt();
    let want = [[-1. - s; 3], [0., 0., 1.], [0., 1., 0.], [s - 1.; 3], [1., 0., 0.]];
    assert_eq!(r.len(), want.len());
    for (r, w) in r.iter().flatten().zip(want.iter().flatten()) {
        assert!((r - w).abs() < 1e-12, "{r} {w}");
    }
}
#[test]
fn infinite_families_stay_partial() {
    assert_eq!(solve("x^2+y^2+z^2=1;x=y*z").status, Status::Partial);
}

#[test]
fn slope_branches() {
    let a = solve("ode((y')^2+y^2=1)");
    assert!(a.result.contains(r"\sin\left(C1 + x\right)"), "{a:?}");
    assert!(a.result.contains("y = -1") && a.result.contains("y = 1"));
    assert_ne!(a.evidence, Evidence::Unchecked);
    let a = solve("ode((y')^2-(x+y)*y'+x*y=0)");
    assert!(a.result.contains("e^{x}") && a.result.contains("x^{2}"), "{a:?}");
    let a = solve("ode(y'=sqrt(4-9*y^2))");
    assert!(a.result.contains("arcsin"), "{a:?}");
}
#[test]
fn numeric_fallback() {
    // mpmath 1.3 odefun, 30 digits.
    let a = solve("ode(y'=x^2+y^2,y(0)=0)");
    assert_eq!((a.status, a.evidence), (Status::Partial, Evidence::Numeric));
    assert!((number(&a, "y(1)") - 0.350_231_844_316_756).abs() < 1e-8, "{a:?}");
    let a = ok("ode(y''=6*y^2+x,y(0)=1,y'(0)=0,x=0.5)");
    assert!((number(&a, "y(0.5)") - 2.02276285430253).abs() < 1e-7, "{a:?}");
    // The solution with y(0)=1 has a pole near x=0.97.
    let a = solve("ode(y'=x^2+y^2,y(0)=1)");
    assert!(!a.assignments.contains_key("y(1)") && a.conditions.iter().any(|c| c.contains("tekillik")));
    assert_eq!(solve("ode(y'=x^2+y^2,y(0)=1,x=2)").status, Status::Unknown);
}
#[test]
fn vertical_level_curve_is_not_a_solution() {
    let a = solve("ode(x*y'=y,y(0)=1)");
    assert_ne!(a.status, Status::Solved, "{a:?}");
    ok("ode(y'=-x/y,y(2)=0)");
}
