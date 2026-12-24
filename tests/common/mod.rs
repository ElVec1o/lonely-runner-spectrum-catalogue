//! Shared helpers for the integration tests (included with `mod common;`).
#![allow(dead_code)]

/// SplitMix64 (fixed seeds, so every run is reproducible).
pub struct SplitMix64(pub u64);
impl SplitMix64 {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    /// random set of `k` distinct speeds in 1..=maxv
    pub fn set(&mut self, k: usize, maxv: u64) -> Vec<u64> {
        let mut v: Vec<u64> = Vec::new();
        while v.len() < k {
            let x = 1 + self.below(maxv);
            if !v.contains(&x) {
                v.push(x);
            }
        }
        v.sort_unstable();
        v
    }
}

pub fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// The control battery: (set, ML as reduced fraction).
pub fn controls() -> Vec<(Vec<u64>, (u64, u64))> {
    vec![
        (vec![1, 2, 3, 4, 5], (1, 6)),
        (vec![1, 3, 4, 7], (1, 5)),
        (vec![7, 19], (1, 2)),
        (vec![3, 4, 7, 11], (2, 9)),
        (vec![1, 4, 6, 7, 10, 11, 12, 13, 16, 17, 19, 23], (1, 9)),
        (vec![1, 5, 6, 11, 16, 17], (5, 33)),
        (vec![1, 2, 3, 4, 5, 7, 12], (1, 8)),
        (vec![1, 2, 3, 4, 5, 7, 18], (3, 23)),
        (vec![1, 3, 4, 5, 7, 13, 18], (3, 23)),
        (vec![2, 3, 6], (1, 3)),
        (vec![5], (1, 2)),
    ]
}

/// A routine under test: set -> (num, den) as returned (the harness checks lowest terms itself).
pub type MlFn = dyn Fn(&[u64]) -> (u64, u64);

/// The standard suite every ML routine must pass: controls, lowest terms, coprime numerator.
/// Returns a list of failures (empty = pass).
pub fn suite(f: &MlFn) -> Vec<String> {
    let mut bad = Vec::new();
    for (v, e) in controls() {
        let r = f(&v);
        if r != e {
            bad.push(format!("{:?}: got {}/{} expected {}/{}", v, r.0, r.1, e.0, e.1));
        }
    }
    // lowest terms and coprime numerator on random sets
    let mut rng = SplitMix64(0xC0FF_EE00);
    for _ in 0..300 {
        let k = 2 + rng.below(5) as usize;
        let v = rng.set(k, 40);
        let r = f(&v);
        if gcd(r.0, r.1) != 1 {
            bad.push(format!("{:?}: value {}/{} not in lowest terms (numerator not coprime to denominator)", v, r.0, r.1));
        }
    }
    bad
}
