//! Lexicographic bases of zero-dimensional ideals: a graded basis first, then
//! the FGLM change of order by linear algebra in the finite quotient ring.
//!
//! A reduced lexicographic basis is unique, so this returns the same basis as a
//! direct computation, usually with far smaller intermediate coefficients.
use super::{BigMultiPoly, Monomial};
use crate::bigint::{BigInt, BigRational as Q};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

const MAX_PAIRS: usize = 3000;
const MAX_BASIS: usize = 128;
const MAX_STEPS: usize = 20_000;
const MAX_DIMENSION: usize = 64;

/// Exponents compared in graded reverse lexicographic order.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Graded(Vec<u32>);

impl Graded {
    fn degree(&self) -> u32 {
        self.0.iter().sum()
    }
    fn divides(&self, other: &Self) -> bool {
        self.0.iter().zip(&other.0).all(|(a, b)| a <= b)
    }
    fn lcm(&self, other: &Self) -> Self {
        Self(self.0.iter().zip(&other.0).map(|(a, b)| *a.max(b)).collect())
    }
    fn times(&self, other: &Self) -> Self {
        Self(self.0.iter().zip(&other.0).map(|(a, b)| a + b).collect())
    }
    /// `self / other`, for a known divisor.
    fn over(&self, other: &Self) -> Self {
        Self(self.0.iter().zip(&other.0).map(|(a, b)| a - b).collect())
    }
    fn coprime(&self, other: &Self) -> bool {
        self.0.iter().zip(&other.0).all(|(a, b)| *a == 0 || *b == 0)
    }
}
impl Ord for Graded {
    fn cmp(&self, other: &Self) -> Ordering {
        self.degree().cmp(&other.degree()).then_with(|| {
            // The monomial with the smaller exponent in the last variable is larger.
            other.0.iter().rev().cmp(self.0.iter().rev())
        })
    }
}
impl PartialOrd for Graded {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

type Poly = BTreeMap<Graded, Q>;

fn lead(p: &Poly) -> &Graded {
    p.last_key_value().expect("basis elements are nonzero").0
}

fn subtract(p: &mut Poly, c: &Q, shift: &Graded, g: &Poly) {
    for (m, k) in g {
        let m = m.times(shift);
        let k = c.clone() * k.clone();
        let value = match p.remove(&m) {
            Some(old) => old - k,
            None => Q::from_int(BigInt::zero()) - k,
        };
        if !value.is_zero() {
            p.insert(m, value);
        }
    }
}

/// Full normal form by monic polynomials.
fn reduce<'a>(mut p: Poly, basis: impl Iterator<Item = &'a Poly> + Clone, steps: &mut usize) -> Option<Poly> {
    let mut rest = Poly::new();
    while let Some((m, c)) = p.last_key_value().map(|(m, c)| (m.clone(), c.clone())) {
        *steps += 1;
        if *steps > MAX_STEPS {
            return None;
        }
        if steps.is_multiple_of(64) {
            crate::limits::tick();
        }
        if let Some(g) = basis.clone().find(|g| lead(g).divides(&m)) {
            subtract(&mut p, &c, &m.over(lead(g)), g);
        } else {
            p.remove(&m);
            rest.insert(m, c);
        }
    }
    Some(rest)
}

fn monic(mut p: Poly) -> Option<Poly> {
    let c = p.last_key_value()?.1.clone();
    let inverse = (Q::from_int(BigInt::one()) / c)?;
    for k in p.values_mut() {
        *k = k.clone() * inverse.clone();
    }
    Some(p)
}

/// Buchberger with the normal selection strategy, product and chain criteria.
fn graded_basis(polys: Vec<Poly>) -> Option<Vec<Poly>> {
    let mut basis: Vec<Poly> = vec![];
    let mut pairs = BTreeSet::new();
    let mut steps = 0;
    let add = |p: Poly, basis: &mut Vec<Poly>, pairs: &mut BTreeSet<(Graded, usize, usize)>| {
        let j = basis.len();
        for (i, g) in basis.iter().enumerate() {
            pairs.insert((lead(g).lcm(lead(&p)), i, j));
        }
        basis.push(p);
    };
    for p in polys {
        let p = reduce(p, basis.iter(), &mut steps)?;
        if !p.is_empty() {
            add(monic(p)?, &mut basis, &mut pairs);
        }
    }
    let mut used = 0;
    while let Some((lcm, i, j)) = pairs.pop_first() {
        used += 1;
        if used > MAX_PAIRS || basis.len() > MAX_BASIS {
            return None;
        }
        crate::limits::tick();
        let (a, b) = (lead(&basis[i]), lead(&basis[j]));
        if a.coprime(b) {
            continue;
        }
        // Skip (i,j) when both pairs through k were handled already.
        let pending = |x: usize, y: usize| {
            let (x, y) = (x.min(y), x.max(y));
            pairs.contains(&(lead(&basis[x]).lcm(lead(&basis[y])), x, y))
        };
        if (0..basis.len()).any(|k| {
            k != i && k != j && lead(&basis[k]).divides(&lcm) && !pending(i, k) && !pending(j, k)
        }) {
            continue;
        }
        let one = Q::from_int(BigInt::one());
        let mut s = Poly::new();
        subtract(&mut s, &one, &lcm.over(b), &basis[j]);
        subtract(&mut s, &(Q::from_int(BigInt::zero()) - one), &lcm.over(a), &basis[i]);
        let r = reduce(s, basis.iter(), &mut steps)?;
        if !r.is_empty() {
            add(monic(r)?, &mut basis, &mut pairs);
        }
    }
    // Keep the minimal leading monomials, then reduce the tails.
    let minimal: Vec<Poly> = basis
        .iter()
        .enumerate()
        .filter(|(i, g)| {
            !basis.iter().enumerate().any(|(j, h)| {
                j != *i && lead(h).divides(lead(g)) && (lead(h) != lead(g) || j < *i)
            })
        })
        .map(|(_, g)| g.clone())
        .collect();
    (0..minimal.len())
        .map(|i| {
            let others = minimal.iter().enumerate().filter(move |(j, _)| *j != i).map(|(_, g)| g);
            reduce(minimal[i].clone(), others, &mut steps)
        })
        .collect()
}

/// Monomials outside the leading ideal, or `None` when there are infinitely
/// many of them or more than the supported dimension.
fn staircase(basis: &[Poly], n: usize) -> Option<Vec<Graded>> {
    let finite = (0..n).all(|v| {
        basis.iter().any(|g| lead(g).0.iter().enumerate().all(|(i, &e)| i == v || e == 0))
    });
    if !finite {
        return None;
    }
    let mut found = BTreeSet::new();
    let mut open = vec![Graded(vec![0; n])];
    while let Some(m) = open.pop() {
        if found.contains(&m) || basis.iter().any(|g| lead(g).divides(&m)) {
            continue;
        }
        for v in 0..n {
            let mut next = m.clone();
            next.0[v] += 1;
            open.push(next);
        }
        found.insert(m);
        if found.len() > MAX_DIMENSION {
            return None;
        }
    }
    Some(found.into_iter().collect())
}

/// The reduced lexicographic basis, or `None` when the ideal is not
/// zero-dimensional or a work limit is reached.
pub(super) fn lex_basis(polys: &[BigMultiPoly], vars: &[String]) -> Option<Vec<BigMultiPoly>> {
    let n = vars.len();
    if polys.iter().filter(|p| !p.terms.is_empty()).count() < n {
        return None;
    }
    let zero = || Q::from_int(BigInt::zero());
    let one = || Q::from_int(BigInt::one());
    let input = polys
        .iter()
        .map(|p| {
            p.terms
                .iter()
                .filter(|(_, c)| !c.is_zero())
                .map(|(m, c)| {
                    let e = vars.iter().map(|v| m.get(v).copied().unwrap_or(0)).collect();
                    (Graded(e), c.clone())
                })
                .collect()
        })
        .collect();
    let basis = graded_basis(input)?;
    let named = |e: &[u32]| -> Monomial {
        vars.iter().zip(e).filter(|(_, k)| **k > 0).map(|(v, k)| (v.clone(), *k)).collect()
    };
    let normal = staircase(&basis, n)?;
    if normal.is_empty() {
        return Some(vec![BigMultiPoly { terms: BTreeMap::from([(Monomial::new(), one())]) }]);
    }
    let dimension = normal.len();
    let index: BTreeMap<&Graded, usize> = normal.iter().enumerate().map(|(i, m)| (m, i)).collect();
    // times[v][i] holds the coordinates of x_v * normal[i].
    let mut times = vec![Vec::with_capacity(dimension); n];
    for (v, table) in times.iter_mut().enumerate() {
        for m in &normal {
            let mut product = m.clone();
            product.0[v] += 1;
            let form = reduce(Poly::from([(product, one())]), basis.iter(), &mut 0)?;
            table.push(form.into_iter().map(|(m, c)| (index[&m], c)).collect::<Vec<_>>());
        }
    }
    let multiply = |v: usize, x: &[Q]| {
        let mut out = vec![zero(); dimension];
        for (c, row) in x.iter().zip(&times[v]).filter(|(c, _)| !c.is_zero()) {
            for (i, k) in row {
                out[*i] = out[*i].clone() + c.clone() * k.clone();
            }
        }
        out
    };

    let mut unit = vec![zero(); dimension];
    unit[index[&Graded(vec![0; n])]] = one();
    // Vec<u32> already compares lexicographically with vars[0] largest.
    let mut open = BTreeMap::from([(vec![0u32; n], unit)]);
    let mut standard: Vec<Vec<u32>> = vec![];
    // Echelon rows: pivot, coordinates, combination of `standard`.
    let mut rows: Vec<(usize, Vec<Q>, Vec<Q>)> = vec![];
    let mut result: Vec<(Vec<u32>, Vec<Q>)> = vec![];
    while let Some((m, coordinates)) = open.pop_first() {
        crate::limits::tick();
        if result.iter().any(|(l, _)| l.iter().zip(&m).all(|(a, b)| a <= b)) {
            continue;
        }
        let mut x = coordinates.clone();
        let mut combination = vec![zero(); standard.len()];
        for (pivot, row, history) in &rows {
            let c = x[*pivot].clone();
            if c.is_zero() {
                continue;
            }
            for (a, b) in x.iter_mut().zip(row).filter(|(_, b)| !b.is_zero()) {
                *a = a.clone() - c.clone() * b.clone();
            }
            for (a, b) in combination.iter_mut().zip(history).filter(|(_, b)| !b.is_zero()) {
                *a = a.clone() - c.clone() * b.clone();
            }
        }
        // Now x = m + sum(combination * standard) in the quotient.
        let Some(pivot) = x.iter().position(|c| !c.is_zero()) else {
            result.push((m, combination));
            continue;
        };
        let inverse = (one() / x[pivot].clone())?;
        combination.push(one());
        for c in x.iter_mut().chain(&mut combination).filter(|c| !c.is_zero()) {
            *c = c.clone() * inverse.clone();
        }
        rows.push((pivot, x, combination));
        for v in 0..n {
            let mut next = m.clone();
            next[v] += 1;
            open.entry(next).or_insert_with(|| multiply(v, &coordinates));
        }
        standard.push(m);
    }
    Some(
        result
            .into_iter()
            .map(|(m, combination)| BigMultiPoly {
                terms: std::iter::once((named(&m), one()))
                    .chain(
                        standard
                            .iter()
                            .zip(combination)
                            .filter(|(_, c)| !c.is_zero())
                            .map(|(s, c)| (named(s), c)),
                    )
                    .collect(),
            })
            .collect(),
    )
}
