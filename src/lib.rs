//! lonely: exact maximum loneliness ML(V) = max over real t of min over v in V of ||t v||
//! (||x|| = distance from x to the nearest integer) for finite sets V of positive integers.
//!
//! * `algo_a`  Algorithm A: the candidate-times method (t = k/(v+w), every numerator k).
//! * `algo_b`  Algorithm B: an exact threshold decision by intersecting unions of closed intervals,
//!             and ML as the largest dyadic threshold that passes, rounded to the unique fraction
//!             of denominator at most 2 max V. A and B share no code (each has its own gcd).
//! * `cert`    certificates in the shape of the Lean lemma `LonelyNP.isML_of_check`, and their checker.
//! * `gens`    generators of families (Theorem V of Bonfioli's one-entry paper, Kravitz sets, K(n)).
//! * `scan`    exhaustive window scans over primitive n-subsets of [1,H].
//! * `table`   reading and re-verifying the catalogue tables.
//!
//! Integer arithmetic only. All ranges are checked; inputs that could overflow are refused with an error.

pub mod algo_a;
pub mod algo_b;
pub mod cert;
pub mod gens;
pub mod scan;
pub mod table;
pub mod build;

/// A fraction num/den. Functions of this crate return it in lowest terms unless stated otherwise.
pub type Ratio = (u64, u64);

/// Largest speed accepted by the algorithms (keeps every intermediate product far below 2^128).
pub const MAX_SPEED: u64 = 1 << 18;

/// Parse "1,5,6,11" (or whitespace/comma separated) into a vector of positive integers.
pub fn parse_speeds(s: &str) -> Result<Vec<u64>, String> {
    let mut v = Vec::new();
    for tok in s.split(|c: char| c == ',' || c.is_whitespace()).filter(|t| !t.is_empty()) {
        let x: u64 = tok.parse().map_err(|_| format!("not a positive integer: '{}'", tok))?;
        if x == 0 {
            return Err("speeds must be positive".into());
        }
        v.push(x);
    }
    if v.is_empty() {
        return Err("empty speed set".into());
    }
    Ok(v)
}

/// Parse "a/b" into a pair of integers (not reduced).
pub fn parse_ratio(s: &str) -> Result<Ratio, String> {
    let mut it = s.split('/');
    let a = it.next().ok_or("empty ratio")?.trim().parse::<u64>().map_err(|_| format!("bad numerator in '{}'", s))?;
    let b = match it.next() {
        Some(t) => t.trim().parse::<u64>().map_err(|_| format!("bad denominator in '{}'", s))?,
        None => 1,
    };
    if it.next().is_some() || b == 0 {
        return Err(format!("bad ratio '{}'", s));
    }
    Ok((a, b))
}

/// Reduce a fraction to lowest terms (0/x becomes 0/1).
pub fn reduce(r: Ratio) -> Ratio {
    if r.0 == 0 {
        return (0, 1);
    }
    let g = gcd_u64(r.0, r.1);
    (r.0 / g, r.1 / g)
}

pub fn gcd_u64(a: u64, b: u64) -> u64 {
    let (mut a, mut b) = (a, b);
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

/// Sorted, de-duplicated copy of a speed set (the set V).
pub fn normalise(v: &[u64]) -> Vec<u64> {
    let mut w = v.to_vec();
    w.sort_unstable();
    w.dedup();
    w
}

pub fn fmt_speeds(v: &[u64]) -> String {
    v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

pub fn fmt_ratio(r: Ratio) -> String {
    format!("{}/{}", r.0, r.1)
}

/// Exact value of min over v in V of ||t v|| at the rational time t = a/b (b > 0), as a reduced fraction.
/// (Independent of both algorithms; used to confirm witness times.)
pub fn min_dist_at(v: &[u64], t: Ratio) -> Result<Ratio, String> {
    let (a, b) = t;
    if b == 0 {
        return Err("zero denominator".into());
    }
    let mut best: Option<u64> = None;
    for &x in v {
        let r = (x as u128 * a as u128 % b as u128) as u64;
        let d = r.min(b - r);
        best = Some(best.map_or(d, |m: u64| m.min(d)));
    }
    Ok(reduce((best.ok_or("empty set")?, b)))
}
