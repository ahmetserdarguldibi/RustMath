//! Lexicographic bases through a graded basis and the FGLM change of order.
use rustmath_core::{Expr, groebner_basis, mathlist_to_expr, parse_auto, poly::MultiPoly};

fn poly(s: &str) -> MultiPoly {
    let e: Expr = mathlist_to_expr(&parse_auto(s)).unwrap();
    MultiPoly::from_expr(&e).unwrap()
}
fn basis(system: &[&str], vars: &[&str]) -> Vec<MultiPoly> {
    let polys: Vec<_> = system.iter().map(|s| poly(s)).collect();
    let vars: Vec<_> = vars.iter().map(|v| v.to_string()).collect();
    groebner_basis(&polys, &vars).unwrap()
}
fn same(got: Vec<MultiPoly>, want: &[&str]) {
    assert_eq!(got.len(), want.len(), "{got:?}");
    for w in want {
        assert!(got.contains(&poly(w)), "{w}: {got:?}");
    }
}

/// Reference bases: SymPy 1.14 `groebner(..., order='lex')`.
#[test]
fn reduced_bases_match_sympy() {
    same(
        basis(&["x*y*z-6", "x+y+z-6", "x*y+y*z+z*x-11"], &["x", "y", "z"]),
        &["x+y+z-6", "y^2+y*z-6*y+z^2-6*z+11", "z^3-6*z^2+11*z-6"],
    );
    same(basis(&["x^2+y^2-5", "x*y-2"], &["x", "y"]), &["x+1/2*y^3-5/2*y", "y^4-5*y^2+4"]);
    // Infinitely many solutions keep the direct computation.
    same(basis(&["x-y*z", "x^2+y^2+z^2-1"], &["x", "y", "z"]), &["x-y*z", "y^2*z^2+y^2+z^2-1"]);
    same(basis(&["x^2+y^2-1", "x^2+y^2-2", "x-y"], &["x", "y"]), &["1"]);
}
