# Lonely runner spectrum catalogue and exact checker

Author: Vico Bonfioli (GitHub: ElVec1o). Version 0.1.0 (2026-12-24). Not peer reviewed. No priority is claimed for any value or list.
Licence: code Apache-2.0, data and text CC-BY-4.0 (see `LICENSE.md`).
Version DOI (0.1.0): 10.5281/zenodo.25607853; concept DOI (all versions): 10.5281/zenodo.25607852.

## What this is

For a finite set V of positive integers let ML(V) = max over real t of min over v in V of ||t v||, where ||x|| is the distance from x to the nearest integer (the maximum loneliness of speeds V in the lonely runner problem). This repository contains

1. **`lonely`**, a small Rust crate (library and command-line program, standard library only, exact integer arithmetic) that computes ML(V) as an exact fraction by **two independent algorithms**, decides ML(V) >= a/b exactly, and writes and re-checks **certificates** in the shape of the Lean lemma `isML_of_check` of the tight-sets repository;
2. a **catalogue** of exact values in four tables (`data/`), each row checked by both algorithms, carrying a *value label* (how the value is checked) and each table carrying a *list-completeness label* (how complete the list is);
3. the OEIS-style drafts of two sequences (`OEIS/drafts.md`), **not submitted**.

Nothing here bears on the truth of the lonely runner conjecture.

## Quick start

```
cargo build --release              # no network needed; no external crates
cargo test                         # the test suite (about a minute; on a small machine use: cargo test --jobs 1)
target/release/lonely ml 1,5,6,11,16,17 1,2,3,4,5,7,18
#  1,5,6,11,16,17   ML=5/33   witness_t=10/33   n_maximisers=1   A=5/33   B=5/33   agree
target/release/lonely ge 1,5,6,11,16,17 5/33       # true
target/release/lonely ge 1,5,6,11,16,17 6/33       # false
target/release/lonely cert 1,5,6,11,16,17 > c.txt  # a certificate
target/release/lonely check c.txt                  # ACCEPTED: ML(1,5,6,11,16,17) = 5/33
scripts/verify_all.sh              # re-verify every row of every table and every certificate
```

Commands: `ml`, `ge`, `cert`, `check`, `emit-lean`, `verify-table`, `theorem-v`, `kn`, `scan`, `catalogue`, `selftest` (run `lonely help`). Exit code 0 means success, 1 a failure (disagreement, rejected certificate, failing row), 2 a usage error.

## The two algorithms

* **Algorithm A** (`src/algo_a.rs`): ML is attained at a time t = k/(v+w) with v, w in V (v = w allowed). A evaluates **every** numerator k = 0..L-1 for every distinct sum L = v+w, with integer arithmetic only, and keeps the best value m/L, then reduces it. It does not filter numerators by a gcd condition (see the regression below).
* **Algorithm B** (`src/algo_b.rs`): for a threshold a/b, {t : ||t v|| >= a/b} is the union of the closed intervals [(j b + a)/(v b), ((j+1) b - a)/(v b)], j = 0..v-1. B intersects the unions for all v in V by a sweep over exact rationals and decides whether the intersection is empty, which is the exact decision `ge(V, a/b)`. ML(V) is then found by bisection on the dyadic thresholds x/2^40 and rounding to the unique fraction of denominator at most 2 max V that lies in the final bracket (an interval shorter than 1/(2 max V)^2). B does not use A's candidate times and the two modules share no code.

Both rely on the fact that ML(V) is a fraction b/(v+w) with v, w in V (so its reduced denominator is at most 2 max V); A uses it through the candidate times, B only through the bound on the denominator. A third routine, `min_dist_at`, evaluates min ||t v|| at a given rational t and confirms every witness time.

**Limits.** Speeds up to 2^18 = 262,144 are accepted; larger inputs are refused with an error. Cost of A is about (number of distinct sums) times (their average size) times a small factor; cost of B is about 40 times the total length of the interval lists. Timings on one core of the author's machine (a laptop under load): `ml` on a set of 8 speeds up to 10,000 and on a set of 14 speeds up to 1,000 (both algorithms, one example each) finished in under a second (timer resolution one second); the window scans of T2 take 1 to 21 seconds per n, and the scan of all primitive 7-subsets of [1,63] (550,524,108 sets) about 11 minutes. Very large or adversarial inputs have not been timed.

## Certificates

A certificate for "ML(V) = p/q" holds V, p, q with 0 < p and 2p <= q; a witness (v, s) with v in V and s < v; and a bound C >= 2 max V. It is accepted by `lonely check` iff the three integer conditions of the Lean lemma `LonelyNP.isML_of_check` hold: (i) for every w in V the Lean test `verify p q v s w` holds, i.e. with r = ((s q + p) w) mod (q v), p (q v) <= q r <= (q-p)(q v); (ii) v + w <= C for all v, w; (iii) for every c <= C and b <= c/2 with p c < q b, every pair (v', s') with v' in V, s' < v' fails `verify b c v' s' w` for some w in V. By the Lean theorem these data imply ML(V) = p/q as a real number. The checker re-runs exactly these integer tests; it uses neither Algorithm A nor Algorithm B and does not trust the program that wrote the certificate. For the two sets V1 = {1,5,6,11,16,17} and V2 = {1,2,3,4,5,7,18} the crate produces the same witness and the same C as the Lean proofs `V1_isML` (witness (16, 11), C = 34) and `V2_isML` (witness (5, 4), C = 36) of doi:10.5281/zenodo.25553522.

`lonely emit-lean V [NAME]` prints a Lean snippet in the form of `V1_isML` (text only). **The snippet is not compiled by this repository and no Lean program was run to produce this release**; the Lean statements cited in the tables were read at source, not rebuilt.

## The tables (data/)

| table | file | rows | what it lists | list-completeness label |
|---|---|---|---|---|
| T1 | `T1_tight.tsv` | 18 | tight primitive sets (ML = 1/(n+1)), n = 1..13 (counts 1,1,1,2,2,1,3,1,1,1,1,1,2) | EXHAUSTIVE-TO-HEIGHT 63 |
| T2 | `T2_second_value.tsv` | 26 | the least value of ML above 1/(n+1) for n = 2..8 and the sets attaining it in a window | EXHAUSTIVE-TO-HEIGHT 300/300/150/75/52/34/24 |
| T3 | `T3_theorem_v.tsv` | 10,219 | ML({1..N} minus {r} plus {m r}) for N = 2..60, N/2 < r <= N, m = 2..12 (Theorem V) | NONE (a generated grid) |
| T4 | `T4_K.tsv` | 209 | the K(n) table, n = 3..211, a computed table of the Theorem V values | NONE (computed table) |

Columns, the exact meaning of each label and the per-table completeness statements are in `data/README.md` and `data/tables.tsv`.

**Value labels** (one per row): `LEAN` (a public Lean 4 theorem states the value; repository, file and theorem name are given in the row), `TWO-IMPL` (A and B of this crate agree, with the witness time and the sharp decision), `LITERATURE` (value stated in a cited paper and reproduced by the crate). Every row, whatever its label, was checked by both algorithms. Counts: T1: 13 `LEAN` rows (11 intervals {1..n}, n = 3..13, and two Theorem V sets) and 5 `TWO-IMPL` rows; T2: 10 `LEAN`, 1 `LITERATURE` ({1,3,4,5,7,13,18}), 15 `TWO-IMPL`; T3: 10,219 `LEAN`; T4: no value label (a computed table; each row's set is checked by A and B). `lonely verify-table` re-checks the labels' syntax, not the Lean theorems.

**Window scans (T2).** `lonely scan n H` enumerates every primitive n-subset of [1,H] and reports those with ML <= 2/(2n+1). For n = 2..8 and H = 300, 300, 150, 75, 52, 34, 24 the numbers of sets enumerated are 27,397, 3,717,040, 18,794,451, 16,767,916, 20,115,725, 5,359,838 and 734,975, equal to the counts in Table 1 of doi:10.5281/zenodo.25553522; in every window no set has ML below 1/(n+1), and the tight sets found are exactly the T1 sets inside the window. In addition `lonely scan n 63 1/(n+1)` for n = 2..7 (1,227; 33,715; 557,815; 6,837,926; 67,154,179 and 550,524,108 primitive subsets of [1,63]) returns exactly the T1 sets with n elements and entries at most 63 (1, 1, 2, 2, 1 and 3 sets) and no set with ML below 1/(n+1); the output is `data/scan_tight_H63_n2-7.txt`. This reproduces the [1,63] census of the tight-sets paper for n <= 7; for n = 8..13 the census is cited, not rerun.

**What the labels do not say.** `EXHAUSTIVE-TO-HEIGHT H` means all sets with entries at most H were examined; sets with larger entries are not covered. A `LEAN` row means a Lean statement of the value exists in a public repository; the match between the Lean statement and the row was done by reading the statement, and the Lean files were not rebuilt for this release.

## How to verify a row independently

1. Parse the `speeds` and `ml` columns. Run `lonely ml SPEEDS`: A and B must agree with the column. Or write your own routine and compare it with `tests/` (the control values and the families below).
2. Check the witness by hand: evaluate ||t v|| at `witness_t` for every speed (for V1 at t = 10/33 the distances are 10/33, 16/33, 2/11, 1/3, 5/33, 5/33; the minimum is 5/33). This proves ML >= the value.
3. For the upper bound use the certificate: `lonely check certs/ID.cert`, or the Lean theorem named in `value_ref`.
4. For T3 recompute beta (the least integer >= N+1-r coprime to r) and the value max(1/(N+1), m/(m r + beta)); for T4 recompute the definition of K(n) in `data/README.md`.

## Tests

`cargo test` runs: the control values (5/33 for {1,5,6,11,16,17}; 3/23 for {1,2,3,4,5,7,18} and {1,3,4,5,7,13,18}; 1/(n+1) for {1..n}, n = 1..40; the pair formula; Kravitz sets {1..n-1,2n} with 2/(2n+1) for n = 3..40 and the family s/(ns+1); the sets {1..n-2, n, 3(n-1)} with 3/(3n+2) at n = 7 and 13; the Theorem V grid N <= 26, m <= 8), 2400 random cross-checks of A against B with a fixed seed, a rational-grid check of A, the regression below, certificate acceptance and rejection (about 1,100 single-integer corruptions; every corrupted certificate that is still accepted is checked to be true), and the shipped tables (T1, T2 and T4 in full, a sample of T3).

**Regression for a coprime-numerator bug.** An earlier routine used by the author kept only candidate times k/L with gcd(k, L) = 1 and returned 2/25 for the set {1,4,6,7,10,11,12,13,16,17,19,23}, whose exact value is 1/9 (the reduced denominator of a maximiser need not be a sum of two speeds). The tests inject this bug (and a bug that returns an unreduced fraction) into Algorithm A and require that the control suite catches both, that the regression row is among the rows that catch the coprime-numerator bug, and that every value returned by A and B is in lowest terms.

## Limitations

* Values are exact for the sets listed; **lists** are only as complete as their label says. T1 for n >= 9 and the "least value above 1/(n+1)" in T2 are not proved by this repository for all sets.
* The two algorithms were written by the same author team and rely on the same fact about ML (a maximum is a fraction with denominator at most 2 max V). They share no code, but they are not independent in the sense of different authors. The certificates are checked by a third routine that follows the Lean lemma.
* Sets above 2^18 are refused; large sets are slow (see Limits).
* The Lean snippet generator is untested against a Lean installation.
* The catalogue does not contain results for n >= 9 windows beyond the tight sets of T1, and it does not copy any third-party table. Where the same set appears in the literature this repository gives a citation in `value_ref` or `source_of_set`; the cited papers were not redistributed.
* The data are not peer reviewed.

## Related deposits and sources

* Tight sets and one added speed in the lonely runner problem, with Lean-certified spectrum values (paper P5), https://doi.org/10.5281/zenodo.25553522 (concept 10.5281/zenodo.25553521): the window tables, the census of [1,63] and the Lean lemma `isML_of_check`.
* Exact loneliness values of dilated one-entry replacements of {1,...,N} (Theorem V), https://doi.org/10.5281/zenodo.24531020; Lean sources, https://doi.org/10.5281/zenodo.24531012 (repository https://github.com/ElVec1o/lonely-runner-near-tight-lean; the paper's repository is https://github.com/ElVec1o/lonely-runner-one-entry-values).
* Deciding loneliness is NP-complete: papers, Lean 4 sources and exact checks, https://doi.org/10.5281/zenodo.25525017.
* L. Goddyn, E. B. Wong, Tight instances of the lonely runner, Integers 6 (2006), #A38; N. Kravitz, Barely lonely runners and very lonely runners, Combinatorial Theory 1 (2021), arXiv:1912.06034; H. T. Fan, A. Sun, Amending the Lonely Runner Spectrum Conjecture, arXiv:2306.10417; H. Yi, K. Gill, R. Kim, B. Bu, Barely lonely runners: four to seven speeds and short odd relations, arXiv:2610.40694. These are cited for context; their tables were not copied.

## Status lines

Every status statement in this repository (a row's label, a table's completeness, a citation) was written after reading its source in this session: the Lean statements in the public repositories, the paper text of the tight-sets repository, and the crate's own output. A statement that could not be read at source is marked in place (for example the Fan-Sun value in row T2-07-2, which is quoted from the tight-sets paper; the original was not re-read).

## AI disclosure

Anthropic's Claude models produced the code, the data and the text of this repository under the direction of the author, Vico Bonfioli, who takes responsibility for it. No AI system is an author. No human expert has read this material. It has not been peer reviewed, and no priority is claimed.

## Citation

See `CITATION.cff`. Version history: `CHANGES.txt`.
