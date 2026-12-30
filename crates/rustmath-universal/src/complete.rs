//! Proof that a list of real roots of one equation is complete.
//!
//! Enclosures use outward rounding on the extended real line. A value set
//! covers only the part of the box on which the expression is defined, so an
//! enclosure without zero excludes every root there. Taylor coefficients give
//! monotone pieces, and their signs on a half line exclude the tails. Any
//! undecided box makes the whole search return `None`.
use super::*;
use rm::interval::Interval as I;

mod growth;

const ORDER: usize = 4;
const ALL: I = I {
    lo: f64::NEG_INFINITY,
    hi: f64::INFINITY,
};

fn down(x: f64, exact: bool) -> f64 {
    if exact { x } else { x.next_down() }
}
fn up(x: f64, exact: bool) -> f64 {
    if exact { x } else { x.next_up() }
}
fn pt(x: f64) -> I {
    I { lo: x, hi: x }
}
fn iv(lo: f64, hi: f64) -> I {
    if lo.is_nan() || hi.is_nan() {
        ALL
    } else {
        I { lo, hi }
    }
}
fn sum(x: f64, y: f64) -> (f64, bool) {
    let s = x + y;
    let t = s - x;
    let err = (x - (s - t)) + (y - t);
    (s, err == 0. || x.is_infinite() || y.is_infinite())
}
fn add(a: I, b: I) -> I {
    let (l, x) = sum(a.lo, b.lo);
    let (h, y) = sum(a.hi, b.hi);
    iv(down(l, x), up(h, y))
}
fn neg(a: I) -> I {
    iv(-a.hi, -a.lo)
}
fn mul(a: I, b: I) -> I {
    let mut out = iv(f64::INFINITY, f64::NEG_INFINITY);
    for x in [a.lo, a.hi] {
        for y in [b.lo, b.hi] {
            // An infinite endpoint stands for unbounded finite values.
            let (p, exact) = if x == 0. || y == 0. {
                (0., true)
            } else {
                let p = x * y;
                let exact = x.is_infinite()
                    || y.is_infinite()
                    || p.abs() > 1e-280 && p.is_finite() && x.mul_add(y, -p) == 0.;
                (p, exact)
            };
            out.lo = out.lo.min(down(p, exact));
            out.hi = out.hi.max(up(p, exact));
        }
    }
    out
}
fn inverse(a: I) -> I {
    let one = |y: f64| {
        let q = 1. / y;
        (q, y.is_infinite() || q.is_finite() && q.mul_add(y, -1.) == 0.)
    };
    if a.lo > 0. || a.hi < 0. {
        let ((l, x), (h, y)) = (one(a.hi), one(a.lo));
        iv(down(l, x), up(h, y))
    } else if a.lo == 0. && a.hi > 0. {
        iv(down(1. / a.hi, a.hi.is_infinite()), f64::INFINITY)
    } else if a.hi == 0. && a.lo < 0. {
        iv(f64::NEG_INFINITY, up(1. / a.lo, a.lo.is_infinite()))
    } else {
        ALL
    }
}
fn scale(a: I, n: f64) -> I {
    mul(a, pt(n))
}
fn over(a: I, n: f64) -> I {
    // Exact division stays exact, unlike a rounded reciprocal.
    let q = |x: f64| {
        let q = x / n;
        (q, x == 0. || x.is_infinite() || q.abs() > 1e-280 && q.mul_add(n, -x) == 0.)
    };
    let ((l, x), (h, y)) = (q(a.lo), q(a.hi));
    iv(down(l, x), up(h, y))
}
fn meet(a: I, b: I) -> I {
    let (lo, hi) = (a.lo.max(b.lo), a.hi.min(b.hi));
    if lo <= hi { iv(lo, hi) } else { a }
}
fn has(a: I, x: f64) -> bool {
    a.lo <= x && x <= a.hi
}
fn around(x: f64) -> I {
    iv(x.next_down(), x.next_up())
}

// Point enclosures. Monotone functions take their range from the endpoints.
fn exp1(x: f64) -> I {
    if x == 0. {
        pt(1.)
    } else if x == f64::NEG_INFINITY {
        pt(0.)
    } else if x > 709. {
        iv(8e307, f64::INFINITY)
    } else if x < -700. {
        iv(0., 1e-300)
    } else if x.abs() > 500. {
        let h = exp1(x / 2.);
        mul(h, h)
    } else {
        boxes::elementary(pt(x), "exp").map_or(iv(0., f64::INFINITY), |y| y.0)
    }
}
fn ln1(x: f64) -> I {
    if x == 1. {
        pt(0.)
    } else if x <= 0. {
        pt(f64::NEG_INFINITY)
    } else if x.is_infinite() {
        pt(x)
    } else {
        boxes::elementary(pt(x), "ln").map_or(iv(f64::NEG_INFINITY, -708.), |y| y.0)
    }
}
fn atan1(x: f64) -> I {
    if x == 0. {
        return pt(0.);
    }
    if x.is_infinite() {
        return scale(around(std::f64::consts::FRAC_PI_2), x.signum());
    }
    // atan x = 2 atan(x / (1 + √(1+x²))), four times, leaves |x| < 0.1.
    let mut z = pt(x);
    for _ in 0..4 {
        let root = sqrt0(add(pt(1.), mul(z, z)));
        z = mul(z, inverse(add(pt(1.), root)));
    }
    let z2 = mul(z, z);
    let mut s = iv(-1e-18, 1e-18);
    for k in (0..10).rev() {
        s = add(neg(mul(s, z2)), over(pt(1.), (2 * k + 1) as f64));
    }
    meet(scale(mul(z, s), 16.), iv(-1.6, 1.6))
}
fn erf1(x: f64) -> I {
    if x < 0. {
        return neg(erf1(-x));
    }
    if x == 0. {
        return pt(0.);
    }
    if x >= 6. {
        return iv(1. - 1e-15, 1.);
    }
    let z = pt(x);
    let z2 = scale(mul(z, z), 2.);
    let (mut term, mut s) = (z, z);
    let mut n = 1.;
    // The ratio is at most 72/(2n+1), so the tail is below the last term.
    while n < 200. {
        term = over(mul(term, z2), 2. * n + 1.);
        s = add(s, term);
        n += 1.;
    }
    s = add(s, iv(0., term.hi));
    let c = inverse(sqrt0(around(std::f64::consts::PI)));
    let e = exp(neg(mul(z, z)));
    meet(scale(mul(mul(s, e), c), 2.), iv(0., 1.))
}
fn exp(a: I) -> I {
    iv(exp1(a.lo).lo.max(0.), exp1(a.hi).hi)
}
fn ln(a: I) -> I {
    iv(ln1(a.lo).lo, ln1(a.hi).hi)
}
fn sqrt0(a: I) -> I {
    let r = |x: f64| {
        let s = x.max(0.).sqrt();
        (s, x <= 0. || x.is_infinite() || s.mul_add(s, -x) == 0. && x > 1e-280)
    };
    let ((l, x), (h, y)) = (r(a.lo), r(a.hi));
    iv(down(l, x), up(h, y))
}
fn monotone(a: I, f: fn(f64) -> I) -> I {
    iv(f(a.lo).lo, f(a.hi).hi)
}
fn sincos(a: I) -> (I, I) {
    use std::f64::consts::{FRAC_PI_2, TAU};
    let unit = iv(-1., 1.);
    if !(a.hi - a.lo).is_finite() || a.hi - a.lo > 6.2 || a.lo.abs().max(a.hi.abs()) > 1e9 {
        return (unit, unit);
    }
    let at = |x: f64| {
        if x == 0. {
            return (pt(0.), pt(1.));
        }
        let k = (x / TAU).round();
        let r = if k == 0. {
            pt(x)
        } else {
            add(pt(x), scale(around(TAU), -k))
        };
        match boxes::elementary(r, "sin") {
            Some((s, c)) => (meet(s, unit), meet(c, unit)),
            None => (unit, unit),
        }
    };
    let ((s, c), (t, d)) = (at(a.lo), at(a.hi));
    let mut out = [
        iv(s.lo.min(t.lo), s.hi.max(t.hi)),
        iv(c.lo.min(d.lo), c.hi.max(d.hi)),
    ];
    // Quarter turns: sin is extreme at odd k, cos at even k.
    let pad = 1e-9 * (1. + a.lo.abs().max(a.hi.abs()));
    if a.lo < a.hi {
        let first = ((a.lo - pad) / FRAC_PI_2).ceil() as i64;
        let last = ((a.hi + pad) / FRAC_PI_2).floor() as i64;
        for k in first..=last {
            match k.rem_euclid(4) {
                0 => out[1].hi = 1.,
                1 => out[0].hi = 1.,
                2 => out[1].lo = -1.,
                _ => out[0].lo = -1.,
            }
        }
    }
    (out[0], out[1])
}

/// Taylor coefficients on a box. `ok`: defined and continuous on all of it.
#[derive(Clone, Copy)]
struct S {
    c: [I; ORDER],
    ok: bool,
}
enum Stop {
    /// Undefined at every point of the box.
    Empty,
    Unsupported,
}
type Out<T = S> = Result<T, Stop>;
impl S {
    fn constant(v: I) -> Self {
        let mut c = [pt(0.); ORDER];
        c[0] = v;
        Self { c, ok: true }
    }
    fn rough(v: I, ok: bool) -> Self {
        let mut c = [ALL; ORDER];
        c[0] = v;
        Self { c, ok }
    }
    fn flat(&self) -> bool {
        self.c[1..].iter().all(|x| x.lo == 0. && x.hi == 0.)
    }
    fn zip(self, b: Self, f: fn(I, I) -> I) -> Self {
        Self {
            c: std::array::from_fn(|k| f(self.c[k], b.c[k])),
            ok: self.ok && b.ok,
        }
    }
    fn add(self, b: Self) -> Self {
        self.zip(b, add)
    }
    fn sub(self, b: Self) -> Self {
        self.zip(b, |x, y| add(x, neg(y)))
    }
    fn map(self, f: impl Fn(I) -> I) -> Self {
        Self {
            c: self.c.map(f),
            ok: self.ok,
        }
    }
    fn times(self, n: f64) -> Self {
        self.map(|x| scale(x, n))
    }
    fn mul(self, b: Self) -> Self {
        Self {
            c: std::array::from_fn(|k| {
                (0..=k).fold(pt(0.), |s, j| add(s, mul(self.c[j], b.c[k - j])))
            }),
            ok: self.ok && b.ok,
        }
    }
    fn inverse(self) -> Out {
        let u = self.c[0];
        if u.lo == 0. && u.hi == 0. {
            return Err(Stop::Empty);
        }
        let v = inverse(u);
        if has(u, 0.) {
            return Ok(Self::rough(v, false));
        }
        let mut y = Self::constant(v);
        y.ok = self.ok;
        for k in 1..ORDER {
            let s = (1..=k).fold(pt(0.), |s, j| add(s, mul(self.c[j], y.c[k - j])));
            y.c[k] = neg(mul(v, s));
        }
        Ok(y)
    }
    fn div(self, b: Self) -> Out {
        if b.flat() && b.c[0].lo == b.c[0].hi && b.c[0].lo != 0. && b.c[0].lo.is_finite() {
            return Ok(self.map(|x| {
                let q = over(x, b.c[0].lo);
                iv(q.lo.min(q.hi), q.lo.max(q.hi))
            }));
        }
        Ok(self.mul(b.inverse()?))
    }
    /// Compose with a function of known range and derivative series.
    fn chain(self, v: I, slope: Self) -> Self {
        let mut y = Self::constant(v);
        y.ok = self.ok;
        for k in 1..ORDER {
            let s = (1..=k).fold(pt(0.), |s, j| {
                add(s, scale(mul(self.c[j], slope.c[k - j]), j as f64))
            });
            y.c[k] = over(s, k as f64);
        }
        y
    }
    fn exp(self) -> Self {
        let mut y = Self::constant(exp(self.c[0]));
        y.ok = self.ok;
        for k in 1..ORDER {
            let s = (1..=k).fold(pt(0.), |s, j| {
                add(s, scale(mul(self.c[j], y.c[k - j]), j as f64))
            });
            y.c[k] = over(s, k as f64);
        }
        y
    }
    fn ln(self) -> Out {
        let u = self.c[0];
        if u.hi <= 0. {
            return Err(Stop::Empty);
        }
        if u.lo <= 0. {
            return Ok(Self::rough(ln(u), false));
        }
        Ok(self.chain(ln(u), self.inverse()?))
    }
    fn sincos(self) -> (Self, Self) {
        let (s, c) = sincos(self.c[0]);
        let (mut s, mut c) = (Self::constant(s), Self::constant(c));
        (s.ok, c.ok) = (self.ok, self.ok);
        for k in 1..ORDER {
            let (mut x, mut y) = (pt(0.), pt(0.));
            for j in 1..=k {
                let u = scale(self.c[j], j as f64);
                x = add(x, mul(u, c.c[k - j]));
                y = add(y, mul(u, s.c[k - j]));
            }
            s.c[k] = over(x, k as f64);
            c.c[k] = neg(over(y, k as f64));
        }
        (s, c)
    }
    fn sqrt(self) -> Out {
        let u = self.c[0];
        if u.hi < 0. {
            return Err(Stop::Empty);
        }
        let v = sqrt0(u);
        if u.lo <= 0. {
            return Ok(Self::rough(v, self.ok && u.lo == 0.));
        }
        let mut y = Self::constant(v);
        y.ok = self.ok;
        let half = inverse(scale(v, 2.));
        for k in 1..ORDER {
            let s = (1..k).fold(self.c[k], |s, j| add(s, neg(mul(y.c[j], y.c[k - j]))));
            y.c[k] = mul(s, half);
        }
        Ok(y)
    }
    fn powi(self, n: u32) -> Self {
        if n == 0 {
            let mut y = Self::constant(pt(1.));
            y.ok = self.ok;
            return y;
        }
        let mut y = (1..n).fold(self, |y, _| y.mul(self));
        // The direct range has no dependency error.
        let u = self.c[0];
        let p = |x: f64| (1..n).fold(pt(x), |y, _| mul(y, pt(x)));
        let (l, h) = (p(u.lo), p(u.hi));
        let range = if n % 2 == 1 || u.lo >= 0. {
            iv(l.lo, h.hi)
        } else if u.hi <= 0. {
            iv(h.lo, l.hi)
        } else {
            iv(0., l.hi.max(h.hi))
        };
        y.c[0] = meet(range, y.c[0]);
        y
    }
    /// Real root convention of the evaluator: odd denominators keep the sign.
    fn powr(self, p: i64, q: i64) -> Out {
        let u = self.c[0];
        if u.lo > 0. {
            let r = over(pt(p as f64), q as f64);
            return Ok(self.ln()?.map(|x| mul(x, r)).exp());
        }
        if q % 2 == 0 {
            if u.hi < 0. {
                return Err(Stop::Empty);
            }
        } else if u.hi < 0. {
            let y = self.times(-1.).powr(p, q)?;
            return Ok(if p % 2 == 0 { y } else { y.times(-1.) });
        }
        if p < 0 {
            return Ok(Self::rough(ALL, false));
        }
        let r = over(pt(p as f64), q as f64);
        let mag = |x: f64| {
            if x <= 0. {
                pt(0.)
            } else {
                exp(mul(ln(pt(x)), r))
            }
        };
        let (left, right) = (mag(-u.lo).hi, mag(u.hi).hi);
        let v = if q % 2 == 0 {
            iv(0., right)
        } else if p % 2 == 0 {
            iv(0., left.max(right))
        } else {
            iv(-left, right)
        };
        Ok(Self::rough(v, self.ok && (q % 2 == 1 || u.lo == 0.)))
    }
    fn erf(self) -> Self {
        let c = scale(inverse(sqrt0(around(std::f64::consts::PI))), 2.);
        let slope = self.mul(self).times(-1.).exp().map(|x| mul(x, c));
        // exp(-u²) needs the square's range, not the product's.
        self.chain(monotone(self.c[0], erf1), slope)
    }
    fn atan(self) -> Out {
        let slope = self.powi(2).add(Self::constant(pt(1.))).inverse()?;
        Ok(self.chain(monotone(self.c[0], atan1), slope))
    }
    fn asin(self) -> Out {
        let u = self.c[0];
        if u.lo > 1. || u.hi < -1. {
            return Err(Stop::Empty);
        }
        let at = |x: f64| {
            let x = x.clamp(-1., 1.);
            let r = sqrt0(mul(add(pt(1.), pt(-x)), add(pt(1.), pt(x))));
            scale(monotone(mul(pt(x), inverse(add(pt(1.), r))), atan1), 2.)
        };
        let v = iv(at(u.lo).lo, at(u.hi).hi);
        if u.lo <= -1. || u.hi >= 1. {
            return Ok(Self::rough(v, self.ok && u.lo >= -1. && u.hi <= 1.));
        }
        let one = Self::constant(pt(1.));
        Ok(self.chain(v, one.sub(self.powi(2)).sqrt()?.inverse()?))
    }
    /// The entire function 1/Γ. Recurrence up to u ≥ 12, then Stirling. The
    /// remainder and its derivatives lie between zero and the next term.
    fn reciprocal_gamma(self) -> Out {
        let u = self.c[0];
        let wide = |v| Ok(Self::rough(v, self.ok));
        let tail = |x: f64| -> Option<I> {
            (x < 160.)
                .then(|| {
                    Self::constant(pt(x))
                        .reciprocal_gamma_series()
                        .map(|y| y.c[0])
                })
                .flatten()
        };
        let decreasing = u.lo >= 1.4617;
        let range = if decreasing {
            let hi = tail(u.lo).map_or(1e-280, |y| y.hi);
            let lo = if u.hi.is_finite() {
                tail(u.hi).map_or(0., |y| y.lo)
            } else {
                0.
            };
            iv(lo.max(0.), hi)
        } else if u.lo >= 0. && u.hi <= 1.4616 {
            match (tail(u.lo), tail(u.hi)) {
                (Some(l), Some(h)) => iv(l.lo.max(0.), h.hi),
                _ => ALL,
            }
        } else if u.lo >= 0. {
            iv(0., 1.13)
        } else {
            ALL
        };
        if u.lo < -150. || u.hi > 160. {
            return wide(range);
        }
        let Some(mut y) = self.reciprocal_gamma_series() else {
            return wide(range);
        };
        y.c[0] = meet(y.c[0], range);
        Ok(y)
    }
    fn reciprocal_gamma_series(self) -> Option<Self> {
        let u = self.c[0];
        let shift = (12. - u.lo).ceil().max(0.);
        let mut product = Self::constant(pt(1.));
        let mut w = self;
        for _ in 0..shift as usize {
            product = product.mul(w);
            w = w.add(Self::constant(pt(1.)));
        }
        let half_log = over(ln(scale(around(std::f64::consts::PI), 2.)), 2.);
        let mut s = w
            .sub(Self::constant(pt(0.5)))
            .mul(w.ln().ok()?)
            .sub(w)
            .add(Self::constant(half_log));
        let inv = w.inverse().ok()?;
        let inv2 = inv.mul(inv);
        let mut p = inv;
        // B₂ₖ / (2k(2k-1)) as fractions.
        let terms = [
            (1., 12.),
            (-1., 360.),
            (1., 1260.),
            (-1., 1680.),
            (1., 1188.),
            (-691., 360360.),
            (1., 156.),
            (-3617., 122400.),
            (43867., 244188.),
        ];
        for (k, (n, d)) in terms.into_iter().enumerate() {
            let term = p.map(|x| over(scale(x, n), d));
            s = s.add(if k + 1 == terms.len() {
                term.map(|x| iv(x.lo.min(0.), x.hi.max(0.)))
            } else {
                term
            });
            p = p.mul(inv2);
        }
        Some(product.mul(s.times(-1.).exp()))
    }
}

/// `n/d`, where `d` collects cleared denominators.
#[derive(Clone, Copy)]
struct F {
    n: S,
    d: Option<S>,
}
impl F {
    fn whole(n: S) -> Self {
        Self { n, d: None }
    }
    fn value(self) -> Out {
        match self.d {
            Some(d) => self.n.div(d),
            None => Ok(self.n),
        }
    }
    fn add(self, b: Self) -> Self {
        let up = |x: S, d: Option<S>| d.map_or(x, |d| x.mul(d));
        Self {
            n: up(self.n, b.d).add(up(b.n, self.d)),
            d: Self::den(self.d, b.d),
        }
    }
    fn den(a: Option<S>, b: Option<S>) -> Option<S> {
        match (a, b) {
            (Some(a), Some(b)) => Some(a.mul(b)),
            (a, b) => a.or(b),
        }
    }
    fn mul(self, b: Self) -> Self {
        Self {
            n: self.n.mul(b.n),
            d: Self::den(self.d, b.d),
        }
    }
    fn neg(self) -> Self {
        Self {
            n: self.n.times(-1.),
            d: self.d,
        }
    }
    fn invert(self) -> Self {
        Self {
            n: self.d.unwrap_or_else(|| {
                let mut one = S::constant(pt(1.));
                one.ok = self.n.ok;
                one
            }),
            d: Some(self.n),
        }
    }
}
fn number(e: &Expr) -> Option<f64> {
    match e {
        Expr::Num(x) if x.is_finite() => Some(*x),
        Expr::Neg(x) => number(x).map(|x| -x),
        _ => None,
    }
}
fn fraction(e: &Expr) -> Option<(i64, i64)> {
    let whole = |e| number(e).filter(|x| x.fract() == 0. && x.abs() < 1e6);
    match e {
        Expr::Neg(x) => fraction(x).map(|(p, q)| (-p, q)),
        Expr::Div(p, q) => {
            let (mut p, mut q) = (whole(p)? as i64, whole(q)? as i64);
            if q == 0 {
                return None;
            }
            let (mut a, mut b) = (p.abs(), q.abs());
            while b > 0 {
                (a, b) = (b, a % b);
            }
            p /= a.max(1) * q.signum();
            q = q.abs() / a.max(1);
            Some((p, q))
        }
        Expr::Num(x) if (2. * x).fract() == 0. && x.abs() < 1e6 => Some(((2. * x) as i64, 2)),
        _ => None,
    }
}
/// `clear` keeps denominators apart, which removes poles from the numerator.
fn eval(e: &Expr, v: &str, x: I, clear: bool) -> Out<F> {
    use Expr::*;
    let rec = |e: &Expr| eval(e, v, x, clear);
    let settle = |f: F| if clear { Ok(f) } else { f.value().map(F::whole) };
    let value = |e: &Expr| rec(e)?.value();
    let one = S::constant(pt(1.));
    Ok(match e {
        Num(k) if k.is_finite() => {
            // Decimal literals were rounded. Short binary ones were not.
            let exact = (k * 1024.).fract() == 0. && k.abs() < 1e12;
            F::whole(S::constant(if exact { pt(*k) } else { around(*k) }))
        }
        Var(s) if s == v => {
            let mut y = S::constant(x);
            y.c[1] = pt(1.);
            F::whole(y)
        }
        Var(s) if s == "pi" || s == "π" => F::whole(S::constant(around(std::f64::consts::PI))),
        Var(s) if s == "e" => F::whole(S::constant(around(std::f64::consts::E))),
        Neg(a) => rec(a)?.neg(),
        Add(a, b) => rec(a)?.add(rec(b)?),
        Sub(a, b) | Equation(a, b) => rec(a)?.add(rec(b)?.neg()),
        Mul(a, b) => rec(a)?.mul(rec(b)?),
        Div(a, b) => {
            let (n, d) = (rec(a)?, rec(b)?);
            if d.n.flat() && d.d.is_none() {
                F {
                    n: n.n.div(d.n)?,
                    d: n.d,
                }
            } else {
                settle(n.mul(d.invert()))?
            }
        }
        Abs(a) => F::whole(absolute(value(a)?)),
        Pow(b, k) => {
            if let Some(n) = number(k).filter(|n| n.fract() == 0. && n.abs() <= 64.) {
                let f = rec(b)?;
                let m = n.abs() as u32;
                let p = F {
                    n: f.n.powi(m),
                    d: f.d.map(|d| d.powi(m)),
                };
                return if n < 0. { settle(p.invert()) } else { Ok(p) };
            }
            let base = value(b)?;
            if let Some((p, q)) = fraction(k) {
                return base.powr(p, q).map(F::whole);
            }
            let expo = value(k)?;
            let same = b == k && matches!(**b, Var(_));
            if let (Some(p), Some(q)) = (integer(base), integer(expo))
                && base.flat() == expo.flat()
                && q.abs() <= 64.
                && x.lo == x.hi
                && p > 0.
            {
                let y = S::constant(pt(p)).powi(q.abs() as u32);
                let y = if q < 0. { y.inverse()? } else { y };
                if y.c[0].lo == y.c[0].hi {
                    let mut rough = S::rough(y.c[0], true);
                    rough.c[1] = base.ln()?.mul(expo).exp().c[1];
                    return Ok(F::whole(rough));
                }
            }
            let u = base.c[0];
            if u.lo > 0. {
                let mut t = expo.mul(base.ln()?);
                if same {
                    t.c[0] = meet(t.c[0], entropy(u));
                }
                F::whole(t.exp())
            } else {
                // Negative bases are defined only at isolated exponents.
                let mag = absolute(base).c[0];
                let bound = |m: I| {
                    let t = if same {
                        let t = entropy(m);
                        iv(t.lo.min(-t.hi), t.hi.max(-t.lo))
                    } else {
                        mul(expo.c[0], ln(m))
                    };
                    exp(t).hi.max(1.)
                };
                let m = if same && x.hi <= 0. {
                    exp(neg(entropy(mag))).hi.max(if x.hi < -1. { 0. } else { 1. })
                } else {
                    bound(mag)
                };
                F::whole(S::rough(iv(-m, m), false))
            }
        }
        Call(f, a) => {
            if matches!(f.as_str(), "gamma" | "Gamma") {
                let u = value(a)?;
                if let Some(k) = integer(u)
                    && (1. ..=18.).contains(&k)
                {
                    let y = (2..k as u64).product::<u64>() as f64;
                    return Ok(F::whole(S::rough(pt(y), true)));
                }
                return settle(F::whole(u.reciprocal_gamma()?).invert());
            }
            let u = value(a)?;
            let ratio = |n: S, d: S| settle(F { n, d: Some(d) });
            match f.as_str() {
                "exp" => F::whole(u.exp()),
                "ln" => F::whole(u.ln()?),
                "log" | "log10" | "log2" => {
                    let base = if f == "log2" { 2. } else { 10. };
                    if let Some(k) = (-9..=9).find(|k| pt(f64::powi(base, *k)) == u.c[0])
                        && (k >= 0 || base == 2.)
                    {
                        return Ok(F::whole(S::rough(pt(k as f64), true)));
                    }
                    let c = inverse(ln1(base));
                    F::whole(u.ln()?.map(|x| mul(x, c)))
                }
                "sin" => F::whole(u.sincos().0),
                "cos" => F::whole(u.sincos().1),
                "tan" => {
                    let (s, c) = u.sincos();
                    ratio(s, c)?
                }
                "cot" => {
                    let (s, c) = u.sincos();
                    ratio(c, s)?
                }
                "sec" => ratio(one, u.sincos().1)?,
                "csc" => ratio(one, u.sincos().0)?,
                "sqrt" => F::whole(u.sqrt()?),
                "cbrt" => F::whole(u.powr(1, 3)?),
                "abs" => F::whole(absolute(u)),
                "sinh" | "cosh" => {
                    let (p, m) = (u.exp(), u.times(-1.).exp());
                    let mut y = if f == "sinh" { p.sub(m) } else { p.add(m) }.times(0.5);
                    if f == "cosh" {
                        y.c[0] = meet(y.c[0], iv(1., f64::INFINITY));
                    }
                    F::whole(y)
                }
                "tanh" => {
                    let d = one.add(u.times(2.).exp());
                    let mut y = one.sub(d.inverse()?.times(2.));
                    if u.c[0] == pt(0.) {
                        y.c[0] = pt(0.);
                    }
                    F::whole(y)
                }
                "arctan" | "atan" => F::whole(u.atan()?),
                "arcsin" | "asin" => F::whole(u.asin()?),
                "arccos" | "acos" => {
                    let half = S::constant(around(std::f64::consts::FRAC_PI_2));
                    F::whole(half.sub(u.asin()?))
                }
                "erf" => F::whole(u.erf()),
                "erfc" => F::whole(one.sub(u.erf())),
                "floor" => step(u, f64::floor),
                "ceil" => step(u, f64::ceil),
                "round" => step(u, f64::round),
                _ => return Err(Stop::Unsupported),
            }
        }
        _ => return Err(Stop::Unsupported),
    })
}
fn integer(s: S) -> Option<f64> {
    (s.c[0].lo == s.c[0].hi && s.c[0].lo.fract() == 0. && s.c[0].lo.is_finite())
        .then_some(s.c[0].lo)
}
fn absolute(u: S) -> S {
    let r = u.c[0];
    if r.lo >= 0. {
        u
    } else if r.hi <= 0. {
        u.times(-1.)
    } else {
        // Generalized slope at the corner, enough for monotonicity.
        let mut y = S::rough(iv(0., r.hi.max(-r.lo)), u.ok);
        y.c[1] = mul(u.c[1], iv(-1., 1.));
        y
    }
}
fn step(u: S, f: fn(f64) -> f64) -> F {
    let v = iv(f(u.c[0].lo), f(u.c[0].hi));
    F::whole(if v.lo == v.hi {
        S {
            ok: u.ok,
            ..S::constant(v)
        }
    } else {
        S::rough(v, false)
    })
}
/// Range of x ln x on a subset of [0, ∞).
fn entropy(u: I) -> I {
    let at = |x: f64| {
        if x <= 0. {
            pt(0.)
        } else {
            mul(pt(x), ln1(x))
        }
    };
    let (l, h) = (at(u.lo), at(u.hi));
    let lo = if u.lo <= 0.3679 && u.hi >= 0.3678 {
        -0.367_879_441_171_442_4
    } else {
        l.lo.min(h.lo)
    };
    iv(lo, l.hi.max(h.hi))
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Sign {
    Minus,
    Zero,
    Plus,
    Maybe,
}
fn sign(x: I) -> Sign {
    if x.lo > 0. {
        Sign::Plus
    } else if x.hi < 0. {
        Sign::Minus
    } else if x.lo == 0. && x.hi == 0. {
        Sign::Zero
    } else {
        Sign::Maybe
    }
}
#[derive(Clone, Copy, Debug)]
pub(super) struct Found {
    pub lo: f64,
    pub hi: f64,
    /// The equation holds without rounding at this value.
    pub exact: bool,
}
pub(super) struct Proof {
    pub roots: Vec<Found>,
    pub boxes: usize,
    pub tails: Vec<String>,
}
struct Search<'a> {
    e: &'a Expr,
    v: &'a str,
    count: usize,
    roots: Vec<Found>,
}
impl Search<'_> {
    fn at(&mut self, x: I, clear: bool) -> Out {
        self.count += 1;
        eval(self.e, self.v, x, clear).map(|f| f.n)
    }
    fn sign(&mut self, x: f64, clear: bool) -> Sign {
        match self.at(pt(x), clear) {
            Ok(y) if y.ok => sign(y.c[0]),
            _ => Sign::Maybe,
        }
    }
    /// No root on the half line beyond `r`.
    fn tail(&mut self, r: f64, right: bool) -> bool {
        let ray = if right {
            iv(r, f64::INFINITY)
        } else {
            iv(f64::NEG_INFINITY, r)
        };
        for clear in [false, true] {
            let y = match self.at(ray, clear) {
                Err(Stop::Empty) => return true,
                Err(Stop::Unsupported) => return false,
                Ok(y) => y,
            };
            if !has(y.c[0], 0.) {
                return true;
            }
            let Ok(p) = self.at(pt(r), clear) else {
                continue;
            };
            if !y.ok || !p.ok {
                continue;
            }
            for (k, &coefficient) in y.c.iter().enumerate().skip(1) {
                // Derivatives with respect to the outward direction.
                let out = |x: I, j: usize| if right || j.is_multiple_of(2) { x } else { neg(x) };
                let top = out(coefficient, k);
                let want = if top.lo >= 0. {
                    Sign::Plus
                } else if top.hi <= 0. {
                    Sign::Minus
                } else {
                    continue;
                };
                if (0..k).all(|j| sign(out(p.c[j], j)) == want) {
                    return true;
                }
            }
        }
        growth::dominated(self.e, self.v, r, right)
    }
    fn span(&mut self) -> Option<([f64; 2], Vec<String>)> {
        let mut ends = [0.; 2];
        let mut tails = vec![];
        for (i, right) in [(0, false), (1, true)] {
            let r = [2.3, 8.7, 33.1, 129.7, 611.3, 5003.9]
                .into_iter()
                .map(|r| if right { r } else { -r })
                .find(|&r| self.tail(r, right))?;
            ends[i] = r;
            let op = if right { "≥" } else { "≤" };
            tails.push(format!("{} {op} {r}: ifadenin işareti sabit, kök yok", self.v));
        }
        Some((ends, tails))
    }
    /// Shrink a sign change.
    fn refine(&mut self, mut l: f64, mut h: f64, left: Sign, clear: bool) -> Found {
        for _ in 0..200 {
            let mut moved = false;
            let nice = l.midpoint(h).round();
            for x in [nice, l.midpoint(h), l + (h - l) / 4., l + (h - l) * 0.75] {
                if !(l < x && x < h) {
                    continue;
                }
                match self.sign(x, clear) {
                    Sign::Zero => {
                        return Found {
                            lo: x,
                            hi: x,
                            exact: true,
                        };
                    }
                    Sign::Maybe => continue,
                    s if s == left => l = x,
                    _ => h = x,
                }
                moved = true;
            }
            if !moved || h - l <= 2. * f64::EPSILON * l.abs().max(h.abs()) {
                break;
            }
        }
        Found {
            lo: l,
            hi: h,
            exact: false,
        }
    }
    fn push(&mut self, f: Found) {
        if !self.roots.iter().any(|r| r.lo == f.lo && r.hi == f.hi) {
            self.roots.push(f)
        }
    }
    /// Some(()) when every root in the box is known.
    fn settled(&mut self, b: I) -> Option<()> {
        for clear in [false, true] {
            let y = match self.at(b, clear) {
                Err(Stop::Empty) => return Some(()),
                Err(Stop::Unsupported) => return None,
                Ok(y) => y,
            };
            if !has(y.c[0], 0.) {
                return Some(());
            }
            if !y.ok {
                continue;
            }
            if !has(y.c[1], 0.) {
                let (l, h) = (self.sign(b.lo, clear), self.sign(b.hi, clear));
                for (s, x) in [(l, b.lo), (h, b.hi)] {
                    if s == Sign::Zero {
                        self.push(Found {
                            lo: x,
                            hi: x,
                            exact: true,
                        });
                        return Some(());
                    }
                }
                if l == Sign::Maybe || h == Sign::Maybe {
                    continue;
                }
                if l != h {
                    let f = self.refine(b.lo, b.hi, l, clear);
                    self.push(f);
                }
                return Some(());
            }
            // f = cₖ(ξ)(x-p)ᵏ when all lower coefficients vanish at p.
            for x in [
                b.midpoint().round(),
                (2. * b.midpoint()).round() / 2.,
                b.lo,
                b.hi,
            ] {
                if !has(b, x) {
                    continue;
                }
                let Ok(p) = self.at(pt(x), clear) else {
                    continue;
                };
                let order = p.c.iter().take_while(|c| sign(**c) == Sign::Zero).count();
                if p.ok && (1..ORDER).contains(&order) && !has(y.c[order], 0.) {
                    self.push(Found {
                        lo: x,
                        hi: x,
                        exact: true,
                    });
                    return Some(());
                }
            }
        }
        None
    }
    fn region(&mut self, lo: f64, hi: f64) -> Option<()> {
        let mut stack = vec![(iv(lo, hi), 0)];
        // Domains of ln, roots and poles often end at zero.
        if lo < 0. && 0. < hi && self.sign(0., true) == Sign::Maybe {
            stack = vec![(iv(0., hi), 0), (iv(lo, 0.), 0)];
        }
        while let Some((b, depth)) = stack.pop() {
            if self.settled(b).is_some() {
                continue;
            }
            if depth >= 48 || self.count > 40_000 {
                return None;
            }
            // Cut away from roots, so that both halves see definite signs.
            let mut cut = None;
            for t in [0.493, 0.41, 0.57, 0.463, 0.531] {
                let m = b.lo + (b.hi - b.lo) * t;
                if !(b.lo < m && m < b.hi) {
                    return None;
                }
                cut = cut.or(Some(m));
                if !matches!(self.sign(m, true), Sign::Maybe) {
                    cut = Some(m);
                    break;
                }
            }
            let m = cut?;
            stack.push((iv(m, b.hi), depth + 1));
            stack.push((iv(b.lo, m), depth + 1));
        }
        Some(())
    }
}
/// A finite interval that contains every root, with the reasons.
pub(super) fn span(e: &Expr, v: &str) -> Option<([f64; 2], Vec<String>)> {
    Search {
        e,
        v,
        count: 0,
        roots: vec![],
    }
    .span()
}
/// Does `e` vanish at `x`? `None` when rounding leaves it open.
pub(super) fn vanishes(e: &Expr, v: &str, x: f64, exact: bool) -> Option<bool> {
    let b = if exact { pt(x) } else { around(x) };
    match eval(e, v, b, false) {
        Err(Stop::Empty) => Some(false),
        Err(Stop::Unsupported) => None,
        Ok(y) if !has(y.n.c[0], 0.) => Some(false),
        Ok(y) if exact && y.n.ok && sign(y.n.c[0]) == Sign::Zero => Some(true),
        _ => None,
    }
}
/// All real roots of `e = 0`, inside closed bounds or on the whole line.
pub(super) fn prove(e: &Expr, v: &str, bounds: Option<[f64; 2]>) -> Option<Proof> {
    let mut s = Search {
        e,
        v,
        count: 0,
        roots: vec![],
    };
    // Reject unsupported expressions before any work.
    if matches!(s.at(pt(0.5), true), Err(Stop::Unsupported)) {
        return None;
    }
    let ([lo, hi], tails) = match bounds {
        Some(b) => (b, vec![]),
        None => s.span()?,
    };
    // Widen slightly when a bound cannot be separated from a root.
    let mut outer = [lo, hi];
    for (x, d) in outer.iter_mut().zip([-1., 1.]) {
        let start = *x;
        for k in 0..6 {
            if !matches!(s.sign(*x, true), Sign::Maybe) {
                break;
            }
            *x = start + d * (1. + start.abs()) * 1e-12 * f64::powi(10., k);
        }
    }
    s.region(outer[0], outer[1])?;
    let mut roots = vec![];
    for f in std::mem::take(&mut s.roots) {
        if f.hi < lo || f.lo > hi {
            continue;
        }
        if !f.exact && (f.lo < lo || f.hi > hi) {
            return None;
        }
        // A cleared denominator may vanish at the numerator's root.
        match s.at(iv(f.lo, f.hi), false) {
            Err(Stop::Empty) => continue,
            Ok(y) if y.ok && has(y.c[0], 0.) => roots.push(f),
            _ => return None,
        }
    }
    roots.sort_by(|a, b| a.lo.total_cmp(&b.lo));
    Some(Proof {
        roots,
        boxes: s.count,
        tails,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Enclosures must contain mpmath values.
    #[test]
    fn enclosures() {
        for (f, x, value, width) in [
            ("gamma(x)", 0.5, 1.772_453_850_905_516_f64, 1e-11),
            ("gamma(x)", -4.5, -0.060_019_601_300_504_25, 1e-11),
            ("gamma(x)", 20.5, 5.406_242_982_335_075e17, 1e7),
            ("erf(x)", 0.5, 0.520_499_877_813_046_5, 1e-12),
            ("erf(x)", 3.25, 0.999_995_697_220_536_3, 1e-9),
            ("arctan(x)", 3., 1.249_045_772_398_254_4, 1e-12),
            ("arcsin(x)", 0.75, 0.848_062_078_981_481, 1e-12),
            ("x^x", 2.5, 9.882_117_688_026_186, 1e-11),
            ("x^(1/3)", -5., -1.709_975_946_676_697, 1e-12),
            ("sin(x)", 1000.25, 0.940_308_668_156_069_2, 1e-9),
        ] {
            let e = parse(f).unwrap();
            let Ok(y) = eval(&e, "x", pt(x), false) else {
                panic!("{f}")
            };
            let y = y.n.c[0];
            let slack = 4. * f64::EPSILON * value.abs();
            assert!(
                y.lo <= value + slack && y.hi >= value - slack,
                "{f} {x} {y:?}"
            );
            assert!(y.hi - y.lo < width, "{f} {x} {y:?}");
        }
    }
    /// Sampled values and slopes stay inside box enclosures.
    #[test]
    fn boxes_contain_samples() {
        for f in [
            "gamma(x)",
            "erf(x)",
            "x^x",
            "tan(x)",
            "sin(x)*exp(-x)",
            "abs(x-1)*ln(x+4)",
            "x^(2/3)",
            "x^(1/3)",
            "arctan(x^2-1)",
            "cosh(x)/(x-3)",
            "sqrt(x+2)",
            "arccos(x/4)",
            "tanh(x)",
            "floor(x)+x",
        ] {
            let e = parse(f).unwrap();
            for i in 0..160 {
                let lo = -4. + 0.05 * i as f64;
                for width in [0.013, 0.2, 1.7] {
                    let b = iv(lo, lo + width);
                    let y = eval(&e, "x", b, false).and_then(F::value);
                    for k in 0..=8 {
                        let x = (lo + width * k as f64 / 8.).min(b.hi);
                        let Ok(t) = rm::eval(&e, &HashMap::from([("x".to_string(), x)])) else {
                            continue;
                        };
                        if !t.is_finite() || t.abs() > 1e12 {
                            continue;
                        }
                        let Ok(y) = &y else { panic!("{f} {b:?} {x} {t}") };
                        let slack = 1e-9 * (1. + t.abs());
                        assert!(
                            y.c[0].lo - slack <= t && t <= y.c[0].hi + slack,
                            "{f} {b:?} {x} {t} {:?}",
                            y.c[0]
                        );
                        let h = 1e-6;
                        if y.ok && x - h > b.lo && x + h < b.hi {
                            let g = |x| rm::eval(&e, &HashMap::from([("x".to_string(), x)]));
                            let (Ok(p), Ok(q)) = (g(x + h), g(x - h)) else {
                                continue;
                            };
                            let s = (p - q) / (2. * h);
                            let slack = 1e-4 * (1. + s.abs());
                            assert!(
                                y.c[1].lo - slack <= s && s <= y.c[1].hi + slack,
                                "{f}' {b:?} {x} {s} {:?}",
                                y.c[1]
                            );
                        }
                    }
                }
            }
        }
    }
}
