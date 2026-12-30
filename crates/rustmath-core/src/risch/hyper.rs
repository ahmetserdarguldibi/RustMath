//! Products of fractional powers whose primitive is a Gauss hypergeometric function:
//! `N(x)·x^m·(a + b xⁿ)^p`, quadratics and pairs of linear factors reduced to it by a shift,
//! and `sin^α u·cos^β u` with its hyperbolic counterpart (DLMF 15.6.1 with c = b + 1).
//!
//! `₂F₁(·; z)` is real for `z < 1`. The expansion point is chosen so that this holds wherever
//! the radicand is positive; where a root of odd order is real for a negative radicand as
//! well, the answer covers the positive side only.
use std::collections::BTreeMap;

use super::*;

const FORM: &str = "Hipergeometrik biçim değil";
const MAX_TERMS: usize = 64;

/// `Σ c·x^k` with rational exponents.
type Sparse = BTreeMap<Q, Q>;

fn quotient(a: &Q, b: &Q) -> Result<Q> {
    Ok((a.clone() / b.clone()).ok_or("Sıfır payda")?)
}

fn half(a: Q) -> Q {
    a * Q::new(BigInt::from_i64(1), BigInt::from_i64(2)).expect("nonzero")
}

fn collect(out: &mut Sparse, k: Q, c: Q) {
    let sum = out.remove(&k).unwrap_or_else(|| q(0)) + c;
    if !sum.is_zero() {
        out.insert(k, sum);
    }
}

fn product(a: &Sparse, b: &Sparse) -> Result<Sparse> {
    let mut out = Sparse::new();
    for (i, x) in a {
        for (j, y) in b {
            collect(&mut out, i.clone() + j.clone(), x.clone() * y.clone());
        }
    }
    if out.len() > MAX_TERMS { Err(LIMIT.into()) } else { Ok(out) }
}

fn raise(a: &Sparse, n: i32) -> Result<Sparse> {
    if n < 0 {
        let [(k, c)] = a.iter().collect::<Vec<_>>()[..] else { return Err(FORM.into()) };
        return raise(&Sparse::from([(q(0) - k.clone(), quotient(&q(1), c)?)]), -n);
    }
    (0..n).try_fold(Sparse::from([(q(0), q(1))]), |s, _| product(&s, a))
}

fn exponent(e: &Expr) -> Result<Q> {
    constant(e).ok_or_else(|| FORM.into())
}

/// Read without the operation counter of the tower arithmetic, which may be used up here.
fn constant(e: &Expr) -> Option<Q> {
    crate::eval_exact_big_rational(e, &Default::default())
}

fn sparse(e: &Expr, var: &str) -> Result<Sparse> {
    use Expr::*;
    if let Some(c) = constant(e) {
        return Ok(if c.is_zero() { Sparse::new() } else { Sparse::from([(q(0), c)]) });
    }
    match e {
        Var(v) if v == var => Ok(Sparse::from([(q(1), q(1))])),
        Neg(a) => product(&sparse(a, var)?, &Sparse::from([(q(0), q(-1))])),
        Add(a, b) | Sub(a, b) => {
            let mut out = sparse(a, var)?;
            for (k, c) in sparse(b, var)? {
                collect(&mut out, k, if matches!(e, Sub(..)) { q(0) - c } else { c });
            }
            Ok(out)
        }
        Mul(a, b) => product(&sparse(a, var)?, &sparse(b, var)?),
        Div(a, b) => product(&sparse(a, var)?, &raise(&sparse(b, var)?, -1)?),
        Pow(..) | Call(..) => {
            let (base, p) = algebraic::factors(e)?;
            if std::ptr::eq(base, e) {
                return Err(FORM.into());
            }
            let p = p.as_q().ok_or(FORM)?.clone();
            if matches!(base, Var(v) if v == var) {
                return Ok(Sparse::from([(p, q(1))]));
            }
            raise(&sparse(base, var)?, small(&p)?)
        }
        _ => Err(FORM.into()),
    }
}

/// A factor `(c·x^k)^μ`, kept as written because `x` or `c` may be negative.
struct Monomial {
    base: Expr,
    c: Q,
    k: Q,
    mu: Q,
}

struct Base {
    shown: Expr,
    poly: Sparse,
    p: Q,
}

struct Product {
    var: String,
    /// expression of the integration variable
    symbol: Expr,
    top: Sparse,
    monomials: Vec<Monomial>,
    bases: Vec<Base>,
    /// the fractional factors as they were given
    written: Expr,
    mode: Mode,
}

/// The candidates differ in the part of the real domain they cover; [confirmed] picks one.
#[derive(Clone, Copy)]
struct Mode {
    /// complete the square in `bx + cx²` instead of taking out `x`
    square: bool,
    /// expand every term around infinity and keep the given factors
    far: bool,
}

impl Product {
    fn read(&mut self, e: &Expr, power: &Q) -> Result<()> {
        use Expr::*;
        match e {
            Mul(a, b) if power.is_integer() => {
                self.read(a, power)?;
                self.read(b, power)
            }
            Div(a, b) if power.is_integer() => {
                self.read(a, power)?;
                self.read(b, &(q(0) - power.clone()))
            }
            Neg(a) if power.is_integer() => {
                if small(power)? % 2 != 0 {
                    self.top = product(&self.top, &Sparse::from([(q(0), q(-1))]))?;
                }
                self.read(a, power)
            }
            _ => {
                let (base, p) = algebraic::factors(e)?;
                if !std::ptr::eq(base, e) && power.is_integer() {
                    return self.read(base, &(p.as_q().ok_or(FORM)?.clone() * power.clone()));
                }
                let s = sparse(e, &self.var)?;
                if power.is_integer() && (s.len() == 1 || power.signum() > 0) {
                    self.top = product(&self.top, &raise(&s, small(power)?)?)?;
                    return Ok(());
                }
                if s.is_empty() {
                    return Err(FORM.into());
                }
                self.written = times(self.written.clone(), self::power(e.clone(), rat(power)));
                if s.len() == 1 {
                    let (k, c) = s.into_iter().next().ok_or(FORM)?;
                    self.monomials.push(Monomial { base: e.clone(), c, k, mu: power.clone() });
                } else {
                    self.base(e.clone(), s, power.clone())?;
                }
                Ok(())
            }
        }
    }

    fn base(&mut self, e: Expr, s: Sparse, p: Q) -> Result<()> {
        // an even square: (a + b xⁿ)² with positive a, b and even n
        if let [(k0, a), (k1, b), (k2, c)] = s.iter().collect::<Vec<_>>()[..]
            && k0.is_zero()
            && k1.clone() + k1.clone() == *k2
            && b.clone() * b.clone() == q(4) * a.clone() * c.clone()
            && a.signum() > 0
            && b.signum() > 0
            && small(k1).is_ok_and(|k| k % 2 == 0)
        {
            let g = Sparse::from([(q(0), q(1)), (k1.clone(), half(quotient(b, a)?))]);
            self.monomials.push(Monomial { base: rat(a), c: a.clone(), k: q(0), mu: p.clone() });
            let shown = show(&g, &self.symbol);
            return self.base(shown, g, p * q(2));
        }
        // x^k(a + …)
        let low = s.keys().next().ok_or(FORM)?.clone();
        let quadratic = s.len() == 2 && s.contains_key(&q(1)) && s.contains_key(&q(2));
        if !low.is_zero() && !(quadratic && self.mode.square) {
            let rest: Sparse = s.into_iter().map(|(k, c)| (k - low.clone(), c)).collect();
            let shown = show(&rest, &self.symbol);
            let base = power(self.symbol.clone(), rat(&low));
            self.monomials.push(Monomial { base, c: q(1), k: low, mu: p.clone() });
            return self.base(shown, rest, p);
        }
        match self.bases.iter_mut().find(|b| b.poly == s) {
            Some(b) => b.p = b.p.clone() + p,
            None => self.bases.push(Base { shown: e, poly: s, p }),
        }
        Ok(())
    }

    /// Replace the variable by `u = x + shift`.
    fn shift(&mut self, shift: &Q) -> Result<()> {
        let line = Sparse::from([(q(0), q(0) - shift.clone()), (q(1), q(1))]);
        let line: Sparse = line.into_iter().filter(|(_, c)| !c.is_zero()).collect();
        let moved = |s: &Sparse| -> Result<Sparse> {
            let mut out = Sparse::new();
            for (k, c) in s {
                if k.signum() < 0 {
                    return Err(FORM.into());
                }
                for (j, d) in raise(&line, small(k)?)? {
                    collect(&mut out, j, d * c.clone());
                }
            }
            Ok(out)
        };
        self.top = moved(&self.top)?;
        for b in &mut self.bases {
            b.poly = moved(&b.poly)?;
        }
        self.symbol = plus(self.symbol.clone(), rat(shift));
        Ok(())
    }

    fn integrate(mut self) -> Result<Expr> {
        self.bases.retain(|b| !b.p.is_zero());
        let linear = |s: &Sparse| s.len() == 2 && s.contains_key(&q(0)) && s.contains_key(&q(1));
        if self.bases.len() == 2 && linear(&self.bases[1].poly) {
            self.bases.swap(0, 1);
        }
        // a quadratic that contains the linear factor
        if let [one, two] = &mut self.bases[..]
            && linear(&one.poly)
            && two.poly.keys().next_back() == Some(&q(2))
            && two.poly.keys().all(|k| k.is_integer() && k.signum() >= 0)
        {
            let at = |s: &Sparse, k| s.get(&q(k)).cloned().unwrap_or_else(|| q(0));
            let (b, a) = (at(&one.poly, 0), at(&one.poly, 1));
            let top = quotient(&at(&two.poly, 2), &a)?;
            let low = quotient(&(at(&two.poly, 1) - b.clone() * top.clone()), &a)?;
            if b * low.clone() != at(&two.poly, 0) || low.is_zero() {
                return Err(FORM.into());
            }
            let rest = Sparse::from([(q(0), low), (q(1), top)]);
            one.p = one.p.clone() + two.p.clone();
            *two = Base { shown: show(&rest, &self.symbol), poly: rest, p: two.p.clone() };
            self.bases.retain(|b| !b.p.is_zero());
        }
        let split = match &self.bases[..] {
            [] | [_] => None,
            [a, b] if linear(&a.poly) && linear(&b.poly) && self.monomials.iter().all(|m| m.k.is_zero()) => {
                // u is the factor that leaves a positive constant in the other one
                let zero = |s: &Sparse| quotient(&s[&q(0)], &s[&q(1)]);
                let left = b.poly[&q(0)].clone() - b.poly[&q(1)].clone() * zero(&a.poly)?;
                Some(usize::from(left.signum() < 0))
            }
            _ => return Err(FORM.into()),
        };
        if let Some(j) = split {
            let Base { shown: e, poly: s, p: mu } = self.bases.remove(j);
            let c = s[&q(1)].clone();
            self.shift(&quotient(&s[&q(0)], &c)?)?;
            self.monomials.push(Monomial { base: e, c, k: q(1), mu });
        } else if let [Base { poly: s, .. }] = &self.bases[..]
            && self.monomials.iter().all(|m| m.k.is_zero())
            && let (Some(b), Some(c)) = (s.get(&q(1)), s.get(&q(2)))
        {
            let shift = half(quotient(b, c)?);
            self.shift(&shift)?;
        }
        let shape = match self.bases.pop() {
            None => None,
            Some(Base { poly: s, p, .. }) => {
                let [(zero, a), (n, b)] = s.iter().collect::<Vec<_>>()[..] else { return Err(FORM.into()) };
                if !zero.is_zero() {
                    return Err(FORM.into());
                }
                Some(Binomial { a: a.clone(), b: b.clone(), n: n.clone(), p })
            }
        };
        let mut out = num(0);
        for (j, c) in &self.top {
            out = plus(out, self.term(c, j, shape.as_ref())?);
        }
        Ok(out)
    }

    /// `∏(c x^k)^μ · x^j`
    fn front(&self, j: &Q) -> Result<(Expr, Q)> {
        let (mut out, mut scale, mut left) = (num(1), q(1), j.clone());
        for m in &self.monomials {
            let whole = m.k == q(1) && left.is_integer() && !left.is_zero();
            let mu = if whole {
                let k = small(&left)?;
                scale = quotient(&scale, &m.c.pow_i32(k).ok_or(LIMIT)?)?;
                m.mu.clone() + std::mem::replace(&mut left, q(0))
            } else {
                m.mu.clone()
            };
            out = times(out, power(m.base.clone(), rat(&mu)));
        }
        Ok((times(power(self.symbol.clone(), rat(&left)), out), scale))
    }

    /// `−a/(b xⁿ)`
    fn inverse_argument(&self, a: &Q, b: &Q, n: &Q) -> Result<Expr> {
        let ratio = q(0) - quotient(a, b)?;
        let [top, low] = [&ratio.num, &ratio.den].map(|v| rat(&Q::from_int(v.clone())));
        Ok(over(top, times(low, power(self.symbol.clone(), rat(n)))))
    }

    fn term(&self, own: &Q, j: &Q, shape: Option<&Binomial>) -> Result<Expr> {
        let one = q(1);
        // x·(integrand without the binomial) has degree m + 1
        let m1 = self.monomials.iter().fold(j.clone() + one.clone(), |s, m| s + m.k.clone() * m.mu.clone());
        let (front, scale) = self.front(&(j.clone() + one.clone()))?;
        let c = own.clone() * scale;
        let Some(Binomial { a, b, n, p }) = shape else {
            if m1.is_zero() {
                return Ok(times(times(rat(&c), front), log_abs(self.symbol.clone())));
            }
            return Ok(times(rat(&quotient(&c, &m1)?), front));
        };
        let r = quotient(&m1, n)?;
        let sum = r.clone() + p.clone();
        if self.mode.far {
            // (1−w)·₂F₁(1, 1−r; 1−r−p; w), the Euler transform of the expansion below
            let next = one.clone() - sum.clone();
            if sum.is_zero() || next.is_integer() && next.signum() <= 0 {
                return Err(FORM.into());
            }
            let w = self.inverse_argument(a, b, n)?;
            let args = vec![num(1), rat(&(one.clone() - r)), rat(&next), w.clone()];
            let front = times(power(self.symbol.clone(), rat(&(j.clone() + one))), self.written.clone());
            let scale = rat(&quotient(own, &(n.clone() * sum))?);
            return Ok(times(times(times(scale, front), minus(num(1), w)), Expr::CallMulti("hyp2f1".into(), args)));
        }
        if r.is_integer() || sum.is_integer() || p.is_integer() {
            // elementary: only the constant ratio between the written factors and x^(m+1) is kept
            let x = Expr::Var(self.var.clone());
            let own = times(
                power(x.clone(), rat(&(m1.clone() - one.clone()))),
                power(plus(rat(a), times(rat(b), power(x.clone(), rat(n)))), rat(p)),
            );
            if let Ok(done) = binomial::integrate(&own, &self.var) {
                let done = mixed::replace(&done, &x, &self.symbol);
                let ratio = if self.monomials.is_empty() { num(1) } else { over(front, power(self.symbol.clone(), rat(&m1))) };
                return Ok(times(times(rat(&c), ratio), done));
            }
        }
        let odd = small(n).is_ok_and(|n| n % 2 != 0);
        let hyper = |r: Q, z: Expr| -> Result<Expr> {
            let next = r.clone() + q(1);
            if next.is_integer() && next.signum() <= 0 {
                return Err(FORM.into());
            }
            Ok(Expr::CallMulti("hyp2f1".into(), vec![rat(&(q(0) - p.clone())), rat(&r), rat(&next), z]))
        };
        if a.signum() < 0 && (b.signum() > 0 || odd) {
            // around infinity, where bxⁿ dominates
            let s = m1 + n.clone() * p.clone();
            let lead = times(rat(b), power(self.symbol.clone(), rat(n)));
            let z = self.inverse_argument(a, b, n)?;
            let f = hyper(q(0) - sum, z)?;
            return Ok(times(times(times(rat(&quotient(&c, &s)?), front), power(lead, rat(p))), f));
        }
        let slope = q(0) - quotient(b, a)?;
        let z = match self.monomials.iter().find(|m| m.k == q(1)) {
            Some(m) if *n == q(1) => times(rat(&quotient(&slope, &m.c)?), m.base.clone()),
            _ => times(rat(&slope), power(self.symbol.clone(), rat(n))),
        };
        let scale = times(rat(&quotient(&c, &m1)?), constant_power(a, p)?);
        Ok(times(times(scale, front), hyper(r, z)?))
    }
}

struct Binomial {
    a: Q,
    b: Q,
    n: Q,
    p: Q,
}

/// `a^p` without a negative exponent.
fn constant_power(a: &Q, p: &Q) -> Result<Expr> {
    if *a == q(1) {
        return Ok(num(1));
    }
    Ok(if p.signum() < 0 { power(rat(&quotient(&q(1), a)?), rat(&(q(0) - p.clone()))) } else { power(rat(a), rat(p)) })
}

fn show(s: &Sparse, x: &Expr) -> Expr {
    s.iter().fold(num(0), |out, (k, c)| plus(out, times(rat(c), power(x.clone(), rat(k)))))
}

fn algebraic_product(e: &Expr, var: &str, mode: Mode) -> Result<Expr> {
    let mut p = Product {
        var: var.into(),
        symbol: Expr::Var(var.into()),
        top: Sparse::from([(q(0), q(1))]),
        monomials: vec![],
        bases: vec![],
        written: num(1),
        mode,
    };
    p.read(e, &q(1))?;
    p.integrate()
}

/// `Σ c·s^i·C^j` in the sine and cosine (circular or hyperbolic) of one argument.
type Waves = BTreeMap<(Q, Q), Q>;

struct Trig<'a> {
    var: &'a str,
    arg: Option<(Expr, Q)>,
    hyper: bool,
    top: Waves,
    /// fractional powers as written, with their total degrees
    front: Expr,
    degree: (Q, Q),
}

impl Trig<'_> {
    fn waves(&mut self, e: &Expr) -> Result<Waves> {
        use Expr::*;
        let mul = |a: &Waves, b: &Waves| {
            let mut out = Waves::new();
            for ((i, j), x) in a {
                for ((k, l), y) in b {
                    let key = (i.clone() + k.clone(), j.clone() + l.clone());
                    let sum = out.remove(&key).unwrap_or_else(|| q(0)) + x.clone() * y.clone();
                    if !sum.is_zero() {
                        out.insert(key, sum);
                    }
                }
            }
            if out.len() > MAX_TERMS { Err(Failure::from(LIMIT)) } else { Ok(out) }
        };
        let scalar = |c: Q| Waves::from([((q(0), q(0)), c)]);
        if let Some(c) = constant(e) {
            return Ok(scalar(c));
        }
        match e {
            Neg(a) => mul(&self.waves(a)?, &scalar(q(-1))),
            Add(a, b) | Sub(a, b) => {
                let (mut x, y) = (self.waves(a)?, self.waves(b)?);
                for (k, c) in y {
                    let c = if matches!(e, Sub(..)) { q(0) - c } else { c };
                    let sum = x.remove(&k).unwrap_or_else(|| q(0)) + c;
                    if !sum.is_zero() {
                        x.insert(k, sum);
                    }
                }
                Ok(x)
            }
            Mul(a, b) => mul(&self.waves(a)?, &self.waves(b)?),
            Div(a, b) => {
                let (x, y) = (self.waves(a)?, self.waves(b)?);
                let [((i, j), c)] = y.iter().collect::<Vec<_>>()[..] else { return Err(FORM.into()) };
                mul(&x, &Waves::from([((q(0) - i.clone(), q(0) - j.clone()), quotient(&q(1), c)?)]))
            }
            Pow(a, b) if !matches!(&**a, Var(s) if s == "e") => {
                let (mut x, mut n) = (self.waves(a)?, small(&exponent(b)?)?);
                if n < 0 {
                    x = self.waves(&Div(Box::new(num(1)), a.clone()))?;
                    n = -n;
                }
                (0..n).try_fold(scalar(q(1)), |s, _| mul(&s, &x))
            }
            Call(f, u) => {
                let (hyper, i, j) = match f.as_str() {
                    "sin" => (false, 1, 0),
                    "cos" => (false, 0, 1),
                    "tan" => (false, 1, -1),
                    "cot" => (false, -1, 1),
                    "sec" => (false, 0, -1),
                    "csc" => (false, -1, 0),
                    "sinh" => (true, 1, 0),
                    "cosh" => (true, 0, 1),
                    "tanh" => (true, 1, -1),
                    "coth" => (true, -1, 1),
                    "sech" => (true, 0, -1),
                    "csch" => (true, -1, 0),
                    _ => return Err(FORM.into()),
                };
                if let Some((old, _)) = &self.arg {
                    if old != &**u || self.hyper != hyper {
                        return Err(FORM.into());
                    }
                } else {
                    let line = sparse(u, self.var)?;
                    let slope = line.get(&q(1)).ok_or(FORM)?.clone();
                    if line.keys().any(|k| !k.is_zero() && *k != q(1)) {
                        return Err(FORM.into());
                    }
                    self.arg = Some((u.as_ref().clone(), slope));
                    self.hyper = hyper;
                }
                Ok(Waves::from([((q(i), q(j)), q(1))]))
            }
            _ => Err(FORM.into()),
        }
    }

    fn read(&mut self, e: &Expr, sign: i64) -> Result<()> {
        use Expr::*;
        match e {
            Mul(a, b) | Div(a, b) => {
                self.read(a, sign)?;
                return self.read(b, if matches!(e, Div(..)) { -sign } else { sign });
            }
            Neg(a) => {
                self.top.values_mut().for_each(|c| *c = q(0) - c.clone());
                return self.read(a, sign);
            }
            _ => {}
        }
        let (base, p) = algebraic::factors(e).unwrap_or((e, int(1)));
        let p = p.as_q().ok_or(FORM)?.clone() * q(sign);
        if !p.is_integer() {
            let w = self.waves(base)?;
            let [((i, j), _)] = w.iter().collect::<Vec<_>>()[..] else { return Err(FORM.into()) };
            self.degree.0 = self.degree.0.clone() + i.clone() * p.clone();
            self.degree.1 = self.degree.1.clone() + j.clone() * p.clone();
            self.front = times(self.front.clone(), power(base.clone(), rat(&p)));
            return Ok(());
        }
        let factor = if sign > 0 { e.clone() } else { Div(Box::new(num(1)), Box::new(e.clone())) };
        let top = std::mem::take(&mut self.top);
        let w = self.waves(&factor)?;
        for ((i, j), x) in &top {
            for ((k, l), y) in &w {
                let key = (i.clone() + k.clone(), j.clone() + l.clone());
                let sum = self.top.remove(&key).unwrap_or_else(|| q(0)) + x.clone() * y.clone();
                if !sum.is_zero() {
                    self.top.insert(key, sum);
                }
            }
        }
        if self.top.len() > MAX_TERMS { Err(LIMIT.into()) } else { Ok(()) }
    }

    fn integrate(self) -> Result<Expr> {
        let (u, slope) = self.arg.ok_or(FORM)?;
        let (s, c) = if self.hyper { ("sinh", "cosh") } else { ("sin", "cos") };
        let (s, c) = (call(s, u.clone()), call(c, u));
        let mut out = num(0);
        for ((i, j), k) in &self.top {
            let (al, be) = (i.clone() + self.degree.0.clone(), j.clone() + self.degree.1.clone());
            // d(sⁿ⁺¹F) = s^α|C|^(β−1)·C du; the sign of C is carried by the written factors
            let mut part = |s: &Expr, c: &Expr, i: &Q, j: &Q, al: &Q, be: &Q, sign: i64| -> Result<()> {
                let a = half(q(1) - be.clone());
                let b = half(al.clone() + q(1));
                let next = b.clone() + q(1);
                if b.is_zero() || next.is_integer() && next.signum() <= 0 {
                    return Err(FORM.into());
                }
                let square = power(s.clone(), num(2));
                let z = if self.hyper { neg(square) } else { square };
                let f = Expr::CallMulti("hyp2f1".into(), vec![rat(&a), rat(&b), rat(&next), z]);
                let scale = quotient(&(k.clone() * q(sign)), &((al.clone() + q(1)) * slope.clone()))?;
                let own = power(s.clone(), rat(&(i.clone() + q(1))));
                // C^(j−1)·|C|^(1−β)
                let left = j.clone() - be.clone();
                let size = if self.hyper {
                    power(c.clone(), rat(&left))
                } else {
                    let size = Expr::Abs(Box::new(c.clone()));
                    if small(j)? % 2 != 0 { power(size, rat(&left)) } else { times(c.clone(), power(size, rat(&(left - q(1))))) }
                };
                out = plus(out.clone(), times(times(times(times(rat(&scale), own), self.front.clone()), size), f));
                Ok(())
            };
            if part(&s, &c, i, j, &al, &be, 1).is_err() {
                if self.hyper {
                    return Err(FORM.into());
                }
                part(&c, &s, j, i, &be, &al, -1)?;
            }
        }
        Ok(out)
    }
}

fn trigonometric(e: &Expr, var: &str) -> Result<Expr> {
    let mut t = Trig {
        var,
        arg: None,
        hyper: false,
        top: Waves::from([((q(0), q(0)), q(1))]),
        front: num(1),
        degree: (q(0), q(0)),
    };
    t.read(e, 1)?;
    if t.degree.0.is_integer() && t.degree.1.is_integer() {
        return Err(FORM.into());
    }
    t.integrate()
}

/// Whether `e` has a root of a non-constant expression.
pub(crate) fn fractional(e: &Expr, var: &str) -> bool {
    use Expr::*;
    let depends = |a: &Expr| parameters::names(a, "").iter().any(|s| s == var);
    match e {
        Call(f, a) => matches!(f.as_str(), "sqrt" | "cbrt") && depends(a) || fractional(a, var),
        Pow(a, b) => {
            !matches!(&**a, Var(s) if s == "e") && depends(a) && exponent(b).is_ok_and(|k| !k.is_integer())
                || fractional(a, var)
                || fractional(b, var)
        }
        Neg(a) | Abs(a) => fractional(a, var),
        Add(a, b) | Sub(a, b) | Mul(a, b) | Div(a, b) => fractional(a, var) || fractional(b, var),
        _ => false,
    }
}

/// A checked primitive in terms of `₂F₁`.
pub(crate) fn integrate(e: &Expr, var: &str) -> Option<Expr> {
    check_size(e, 1024).ok()?;
    let modes = [(true, false), (false, false), (true, true), (false, true)].map(|(square, far)| Mode { square, far });
    let algebraic = modes.into_iter().map(|mode| {
        field::reset();
        algebraic_product(e, var, mode)
    });
    let trig = std::iter::once_with(|| trigonometric(e, var));
    algebraic.chain(trig).filter_map(|r| r.ok()).find(|out| confirmed(e, out, var))
}

/// Whether no fractional power in `e` has a negative base.
fn principal(e: &Expr, env: &std::collections::HashMap<String, f64>) -> bool {
    use Expr::*;
    let positive = |a: &Expr| !crate::eval(a, env).is_ok_and(|v| v < 0.);
    match e {
        Call(f, a) => (f != "cbrt" || positive(a)) && principal(a, env),
        Pow(a, b) => (constant(b).is_none_or(|k| k.is_integer()) || positive(a)) && principal(a, env),
        Neg(a) | Abs(a) => principal(a, env),
        Add(a, b) | Sub(a, b) | Mul(a, b) | Div(a, b) => principal(a, env) && principal(b, env),
        _ => true,
    }
}

/// The derivative reproduces the integrand at every sample where both are real, and the answer
/// is real wherever the integrand is, apart from odd roots of negative numbers.
fn confirmed(e: &Expr, out: &Expr, var: &str) -> bool {
    let Ok(slope) = crate::differentiate(out, var) else { return false };
    let mut env = std::collections::HashMap::new();
    let dense = (0..120).map(|k| ((k as f64 * 0.618_033_988_749_895).fract() - 0.5) * if k % 2 == 0 { 3. } else { 14. });
    let mut good = 0;
    for x in SAMPLES.iter().copied().chain(dense) {
        env.insert(var.to_owned(), x);
        let value = |e: &Expr| crate::eval(e, &env).ok().filter(|v| v.is_finite());
        let Some(want) = value(e) else { continue };
        let (Some(at), Some(got)) = (value(out), value(&slope)) else {
            // far out the function itself may be lost to rounding, but not leave the real domain
            let outside = !principal(out, &env) || crate::eval(out, &env).is_err_and(|m| m == crate::hypergeometric::DOMAIN);
            if (x.abs() < 5. || outside) && principal(e, &env) {
                return false;
            }
            continue;
        };
        if (got - want).abs() <= 1e-7 * want.abs().max(1e-300) {
            good += 1;
            continue;
        }
        let exact = |e: &Expr| crate::precision::sample(e, var, &Q::from_f64_exact(x)?);
        match (exact(e), exact(&slope)) {
            (Some(a), Some(b)) if (a - b).abs() <= 1e-8 * a.abs() => good += 1,
            (Some(_), Some(_)) => return false,
            // terms of size |F/x| cancel in the derivative
            _ if (got - want).abs() <= 1e-10 * (at / x).abs() => {}
            _ => return false,
        }
    }
    good >= 5
}
