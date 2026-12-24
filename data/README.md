# Data tables: columns, labels, rules

All files are tab-separated text with one header line. Fractions are in lowest terms ("5/33"). A set of speeds is written as comma separated positive integers in increasing order. ML(V) is the maximum over real t of min over v in V of ||t v||, with ||x|| the distance from x to the nearest integer. A set V is **primitive** if gcd(V) = 1 (ML is unchanged by multiplying V by an integer), and **tight** if ML(V) = 1/(|V|+1).

## tables.tsv: one line per table

| column | meaning |
|---|---|
| table_id | T1, T2, T3, T4 |
| file | file name in this directory |
| rows | number of data rows |
| list_completeness | exactly one of PROVED-REFEREED, PROVED-PREPRINT, EXHAUSTIVE-TO-HEIGHT H, CLASSIFICATION-CLAIMED (cite), NONE |
| completeness_detail | what the label means for this table, with sources |

The list-completeness label says how complete the LIST of rows is. It is a property of the table, not of a row. It is separate from the value label, which says how the VALUE in a row is checked.

## Value labels (one per row, column `value_label`)

* `LEAN`: a public Lean 4 theorem in one of the author's repositories states the value (column `value_ref` gives the theorem, file, repository and DOI). The theorem statement was read at source; the correspondence between the statement and the row is by inspection and is not itself machine-checked. In addition the row is checked by the crate (A and B).
* `TWO-IMPL`: no Lean theorem is known to the author for this row; Algorithm A and Algorithm B of the crate in this repository agree on the value, the witness time reproduces it exactly, and the decision `ge` is sharp at the value. The two algorithms share no code but were written by the same author team, so this is not independence in the sense of different authors.
* `LITERATURE`: the value is stated in a cited paper (column `value_ref`) and is reproduced by the crate (A and B).

Every row, whatever its label, was checked by both algorithms before it was written, and `lonely verify-table` repeats that check (see the README of the repository).

## T1_tight.tsv: tight sets for n = 1..13

`id` (T1-nn-k), `n`, `speeds`, `ml` (always 1/(n+1)), `witness_t` (the smallest maximiser t in (0, 1/2]), `n_maximisers` (number of distinct maximisers in (0, 1/2]), `value_label`, `value_ref`, `crate_check` (the checks that passed: `A=B` the two algorithms agree, `witness` the exact minimum distance at `witness_t` equals the value, `ge` the decision is true at the value and false just above it), `cert` (path of a certificate file, see below), `source_of_set` (where the set comes from).

## T2_second_value.tsv: the least value of ML above 1/(n+1), n = 2..8, and the sets attaining it in a window

Window heights H = 300, 300, 150, 75, 52, 34, 24 for n = 2, ..., 8. For each n the crate enumerated every primitive n-subset of [1,H] (the counts of sets, 27,397, 3,717,040, 18,794,451, 16,767,916, 20,115,725, 5,359,838 and 734,975, agree with Table 1 of the tight-sets paper, doi:10.5281/zenodo.25553522), computed the exact value of every set with ML <= 2/(2n+1), and took the least value above 1/(n+1). Columns: `id`, `n`, `height` (H), `speeds`, `ml`, `witness_t`, `n_maximisers`, `value_label`, `value_ref`, `crate_check`, `cert`. A set with larger entries than H may attain the same value; the list is exhaustive only inside the window.

## T3_theorem_v.tsv: one-entry replacements, N = 2..60, m = 2..12

For N >= 2, N/2 < r <= N and m >= 2, the set {1,...,N} \ {r} u {m r} has ML = max(1/(N+1), m/(m r + beta)), where beta is the least integer >= N+1-r coprime to r; it is tight iff m (N+1-r) <= beta. This is Theorem V of the author's one-entry paper, Lean `theoremV` and `theoremV_tight_iff` (all rows are `LEAN`). Columns: `id`, `N`, `r`, `m`, `beta`, `speeds`, `ml`, `tight` (yes/no), `witness_t`, `value_label`, `value_ref`, `crate_check` (`formula`: the Theorem V formula equals the crate value). The range m <= 12 is a choice of this release, not a limit of the theorem.

## T4_K.tsv: the K(n) table, n = 3..211

A COMPUTED TABLE of the Theorem V one-entry values; it is not a theorem about all sets. For n/2 < r <= n put s = n+1-r and beta = beta(n,r). Over all integers m >= 2 with m (s-1) < beta < m s, the one-entry set {1,...,n} \ {r} u {m r} has ML = m/(m r + beta) strictly between 1/(n+1) and 1/n, and its excess is kappa = Q - n P for ML = P/Q in lowest terms, which equals (beta - m (s-1)) / gcd(m, beta). K(n) is the largest excess, with K(n) = 1 when no admissible (r, m) exists. Columns: `n`, `K`, `r`, `m`, `beta` (the earliest maximiser in the order r ascending, m ascending), `ml` (value of that set), `crate_check`. The table was also computed by an earlier program of the author; the crate recomputes every row, the two programs agree for 3 <= n <= 211, and every K(n) row with an admissible (r, m) has its one-entry set checked by A and B. The table says nothing about sets that are not one-entry replacements.

## certs/

Plain text certificates for every row of T1 and T2 (`certs/T1-nn-k.cert`, `certs/T2-nn-k.cert`) in the shape of the Lean lemma `LonelyNP.isML_of_check`. Format and meaning are in `src/cert.rs` and the repository README. `lonely check FILE` re-verifies one from scratch with integer arithmetic only.

## scan_tight_H63_n2-7.txt

Output of `lonely scan n 63 1/(n+1)` for n = 2..7: all primitive n-subsets of [1,63] with ML <= 1/(n+1), with exact values (the header line of each block gives the number of primitive subsets enumerated). It is the evidence behind the statement in the repository README that the crate reproduces the [1,63] census for n <= 7.
