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

fn roots(a: &Answer) -> Vec<f64> {
    a.roots.iter().map(|r| r.re).collect()
}
/// Unbounded searches end with a proof, so the lists are complete.
#[test]
fn complete_root_sets() {
    for (s, expected) in [
        ("exp(x)=x+2", vec![-1.841_405_660_436_960_6, 1.146_193_220_620_582_6]),
        // The scan used to miss the root near zero.
        ("ln(x)=2*x-5", vec![0.006_830_627_434_450_452, 3.059_052_635_970_772]),
        ("2^x=x^2", vec![-0.766_664_695_962_123, 2., 4.]),
        ("exp(x)=x+1", vec![0.]),
        ("x^x=2", vec![1.559_610_469_462_369_3]),
        ("erf(x)=1/2", vec![0.476_936_276_204_469_9]),
        ("exp(x)=x^10", vec![-0.912_765_271_608_622_6, 1.118_325_591_589_629_7, 35.771_520_639_572_97]),
        ("abs(x)+x=2", vec![1.]),
        ("solve(tan(x)=x,x,-5,5)", vec![-4.493_409_457_909_064, 0., 4.493_409_457_909_064]),
        (
            "solve(gamma(x)=3,x,-6.5,4)",
            vec![
                -5.999_536_634_955_363,
                -5.002_764_738_784_911,
                -3.985_806_627_508_044,
                -3.052_241_143_697_665,
                -1.781_187_971_456_716,
                -1.339_801_993_581_878,
                0.299_197_622_817_332_6,
                3.405_869_986_309_567,
            ],
        ),
    ] {
        let a = ok(s);
        assert_eq!(a.evidence, Evidence::Certified, "{s}");
        let r = roots(&a);
        assert_eq!(r.len(), expected.len(), "{s}: {r:?}");
        for (x, y) in r.iter().zip(&expected) {
            assert!((x - y).abs() < 1e-11 * (1. + y.abs()), "{s}: {r:?}");
        }
    }
    for s in ["exp(x)=0", "1/x=exp(-x)", "ln(x)=x^2", "gamma(x)=0"] {
        assert_eq!(solve(s).status, Status::NoSolution, "{s}");
    }
    // Infinitely many roots, or an undecided domain, never become complete.
    for s in ["gamma(x)=3", "sin(x)=1/x", "tan(x)=x"] {
        assert_eq!(solve(s).status, Status::Partial, "{s}");
    }
    let a = ok("exp(2*x)-3*exp(x)+2=0");
    assert!(a.result.contains(r"\ln"), "{a:?}");
}
#[test]
fn step_functions() {
    for (s, result) in [
        ("floor(x)+x=4.5", "x ∈ {5/2}"),
        ("floor(x)=3", "x ∈ [3, 4)"),
        ("ceil(x)=3", "x ∈ (2, 3]"),
        ("round(x)=2", "x ∈ [3/2, 5/2)"),
        ("round(x)=0", "x ∈ (-1/2, 1/2)"),
        ("floor(2*x)+floor(3*x)=7", "x ∈ [3/2, 5/3)"),
        ("floor(-x)=2", "x ∈ (-3, -2]"),
        ("floor(x)*x=7", "x ∈ {-7/3}"),
        ("solve(floor(x)=x,x,0,3)", "x ∈ {0, 1, 2, 3}"),
        ("solve(floor(x)=2,x,0,2.5)", "x ∈ [2, 5/2]"),
    ] {
        let a = solve(s);
        assert_eq!(a.status, Status::Solved, "{s}: {a:?}");
        assert_eq!(a.result, result, "{s}");
    }
    for s in ["floor(x)+x=3.5", "floor(x)^2=x+1", "floor(x)=1/2"] {
        assert_eq!(solve(s).status, Status::NoSolution, "{s}");
    }
}
#[test]
fn parametric_cubic_and_quartic() {
    let a = ok("solve(a*x^3+b*x+c=0,x)");
    assert_eq!(a.evidence, Evidence::Symbolic);
    for part in [
        r"a\ne 0,\ p=\frac{b}{a},\ q=\frac{c}{a}",
        r"\Delta>0:",
        r"\Delta<0:",
        r"\Delta=0,\ p\ne 0:\ x=\frac{3q}{p}",
        r"a=0,\ b\ne 0:",
        r"a=0,\ b=0,\ c\ne 0:\ \emptyset",
    ] {
        assert!(a.result.contains(part), "{part}: {}", a.result);
    }
    let a = ok("solve(x^4+a*x+1=0,x)");
    assert!(a.result.contains(r"P=0,\ Q=a,\ R=1") && a.result.contains(r"T<0:\ \emptyset"));
    // Auxiliary names avoid the parameters.
    let a = ok("solve(x^3-3*p*x+q=0,x)");
    assert!(a.result.contains(r"p_{0}=-3p,\ q_{0}=q"), "{a:?}");
    let request = |s: &str| {
        rustmath_universal::run(
            serde_json::from_value(serde_json::json!({"input": s, "domain": "complex"})).unwrap(),
        )
    };
    let a = request("solve(a*x^3+b*x+c=0,x)");
    assert!(a.result.contains(r"\omega") && a.result.contains(r"\mathbb{C}"), "{a:?}");
    let a = request("solve(x^4+a*x+1=0,x)");
    assert!(a.result.contains(r"m\ne 0"), "{a:?}");
    assert_eq!(solve("solve(a*x^5+x=1,x)").status, Status::Unsupported);
}
