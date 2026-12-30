//! Primitives with fractional powers in terms of ₂F₁, checked against quadrature of the
//! integrand (independent of the derivative check inside the solver).
use std::collections::HashMap;

use rustmath_core::*;

fn parsed(s: &str) -> Expr {
    mathlist_to_expr(&parse_auto(s)).unwrap()
}

fn at(e: &Expr, x: f64) -> f64 {
    eval(e, &HashMap::from([("x".to_string(), x)])).unwrap()
}

/// Composite Gauss–Legendre rule with five nodes.
fn area(f: &Expr, a: f64, b: f64) -> f64 {
    let nodes = [
        (0.0, 128.0 / 225.0),
        (0.538_469_310_105_683, 0.478_628_670_499_366_5),
        (-0.538_469_310_105_683, 0.478_628_670_499_366_5),
        (0.906_179_845_938_664, 0.236_926_885_056_189_1),
        (-0.906_179_845_938_664, 0.236_926_885_056_189_1),
    ];
    let h = (b - a) / 64.0;
    (0..64).map(|k| nodes.iter().map(|(t, w)| w * at(f, a + h * (k as f64 + 0.5 + t / 2.0))).sum::<f64>() * h / 2.0).sum()
}

#[test]
fn definite_values_match_quadrature() {
    for (source, intervals) in [
        ("1/(x^2+1)^(1/3)", &[(-3.0, 2.0), (5.0, 9.0)][..]),
        ("1/(x^3+1)^(1/4)", &[(-0.9, 2.5), (4.0, 7.0)]),
        ("(x^2-1)^(1/3)", &[(1.2, 4.0), (-5.0, -1.5)]),
        ("x^4/(2-3*x^2)^(1/4)", &[(-0.7, 0.7)]),
        ("(x^2+x)/(2+3*x+5*x^2)^(1/4)", &[(-2.0, 1.5)]),
        ("1/(3*x+5*x^2)^(5/3)", &[(0.3, 2.0), (-3.0, -0.9)]),
        ("(5+7*x)^(3/4)/(2+3*x)^(5/2)", &[(-0.5, 2.0)]),
        ("(x^2+21*x+110)^(1/4)/(x+10)^2", &[(-9.5, -3.0), (-20.0, -11.5)]),
        ("x^3/sqrt(2+3/x^3)", &[(0.4, 2.0), (-3.0, -1.4)]),
        ("1/(x^2*(2+3*x^(3/2))^(2/3))", &[(0.4, 3.0)]),
        ("(4+12*x^2+9*x^4)^(1/6)", &[(-1.0, 2.0)]),
        ("cos(x)^(1/3)", &[(-1.2, 1.2), (2.0, 4.0)]),
        ("(1+cos(x)^2)*(3*sec(x))^(1/3)", &[(-1.0, 1.2)]),
        ("1/(3*sinh(x))^(4/3)", &[(0.4, 2.0)]),
        ("1/(x^2+1)^(1/3)+sin(x)", &[(-1.0, 2.0)]),
    ] {
        let f = parsed(source);
        let primitive = symbolic_integrate(&f, "x").unwrap_or_else(|e| panic!("{source}: {e}"));
        assert!(format!("{primitive:?}").contains("hyp2f1"), "{source}");
        for &(a, b) in intervals {
            let (got, want) = (at(&primitive, b) - at(&primitive, a), area(&f, a, b));
            assert!((got - want).abs() < 1e-7 * (1.0 + want.abs()), "{source} on [{a}, {b}]: {got} vs {want}");
        }
    }
}

#[test]
fn simplest_form_and_elementary_neighbours() {
    let shown = |s: &str| expr_to_latex(&symbolic_integrate(&parsed(s), "x").unwrap());
    assert_eq!(
        shown("1/(x^2+1)^(1/3)"),
        r"x \cdot {}_{2}F_{1}\left(\frac{1}{3}, \frac{1}{2}; \frac{3}{2}; -x^{2}\right)"
    );
    // a primitive in elementary functions is still preferred
    for s in ["x/(x^2+1)^(1/3)", "x^2/(x^3+1)^(1/4)", "x^3*(x^2+1)^(1/3)", "1/sqrt(x^2+1)"] {
        assert!(!shown(s).contains("F_{1}"), "{s}");
    }
    // the obstruction to an elementary primitive is still reported by the decision procedure
    assert!(matches!(risch_integrate(&parsed("1/(x^2+1)^(1/3)"), "x"), RischOutcome::NonElementary { .. }));
}

const REFERENCE: [(f64, f64); 4] = [(-999.0, 0.22923372208043035), (-1001.0, 0.2291045196290849), (-1e8, 0.006_239_253_814_337_865), (-1e15, 2.9929149086783632e-5)];

#[test]
fn far_arguments_of_the_gauss_function() {
    // mpmath 1.3, 30 digits
    for (x, want) in REFERENCE {
        let got = hypergeometric::hypergeometric(&[1.0 / 3.0, 0.5], &[1.5], x).unwrap();
        assert!((got - want).abs() < 1e-12 * want, "{x}: {got} vs {want}");
    }
    // gamma factors near 1e-165, whose products underflow
    let (a, b, x) = (-0.5, -101.75, -1001.0);
    let want = (1.0f64 - x).powf(-a) * (1.0 + a * x / ((b - 1.0) * (1.0 - x)));
    let got = hypergeometric::hypergeometric(&[a, b], &[b - 1.0], x).unwrap();
    assert!((got - want).abs() < 1e-10 * want, "{got} vs {want}");
}
