import LRSpectrumFull.MaxLoneliness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# SpectrumLaws.Statements: open conjectures on the Lonely Runner spectrum, as `Prop`s

**What this file contains.** Definitions only (no theorems): the literal statements of six published
open problems about the maximum-loneliness spectrum, in the repo language `LRSpectrumFull.ML`
(`MaxLoneliness.lean`) on speed vectors `v : Fin (k+1) → ℤ`.  Convention of the repo (as in
`Sext6/Gap/Defs.lean`): `n = k + 1` is the number of speeds, the Lonely Runner value is `1/(n+1)`.

| Lean name | Source (statement read from the cited papers, the cited papers) |
|---|---|
| `KravitzConj k` | Kravitz, arXiv 1912.06034, Conjecture 1.2 (Loneliness Spectrum Conjecture) |
| `FanSun13 k` | Fan-Sun, arXiv 2306.10417v2, Conjecture 1.3 (Amended Loneliness Spectrum Conjecture) |
| `FanSun61 k` | Fan-Sun, arXiv 2306.10417v2, Conjecture 6.1 (`k ≤ n/2`) |
| `GiriKravitzConj15` | Giri-Kravitz, arXiv 2304.01462, Conjecture 1.5 (`acc(S(n)) = S(n-1)`) |
| `GiriKravitzProblem16` | Giri-Kravitz, arXiv 2304.01462, Problem 1.6, affirmative answer (`S_k(n) = S_{k-l}(n-l)`) |
| `KravitzConj83` | Kravitz, arXiv 1912.06034, Conjecture 8.3 (one very fast runner) |
| `KravitzConj114` | Kravitz, arXiv 1912.06034, Conjecture 11.4 (`ML ≠ 3/(3n+2)` for speeds `≤ 1.501 n`) |

Conventions fixed here (each is also recorded in the docstring of the definition):
* The authors' `s, k ∈ ℕ` are taken as positive integers (`1 ≤ s`, `1 ≤ c`).  This changes nothing:
  `s = 0` would give the value `0`, which `ML` never takes on positive speeds, and `c = 0` gives `1/n`,
  which is covered by the alternative `ML ≥ 1/n`.
* The Fan-Sun excess letter `k` is renamed `c` (the letter `k` is the repo's `n - 1`).
* `S̃(n)` of Giri-Kravitz (values of `ML` over tuples of nonzero integers, i.e. over the
  one-dimensional proper subtori) is `nSpec k` with `n = k + 1`.  Giri-Kravitz state 1.5 and 1.6 for
  `S(n) = 1/2 - S̃(n)`; the map `x ↦ 1/2 - x` is an isometry of `ℝ`, so both statements are unchanged
  when written for `S̃` (accumulation points and set equality commute with it).
* `1.501 n` in Conjecture 11.4 is written `1000 v ≤ 1501 n` (integer form, same condition).

**Status.** Definitions only; nothing is claimed about their truth here.  The only theorems about
them in this package are: `SpectrumLaws.KravitzFails` (`¬ KravitzConj k` for `6 ∣ k`, `k > 0`,
UNCONDITIONAL) and `SpectrumLaws.FanSun` (consequences of `FanSun13 k`, CONDITIONAL on it).

**Skipped (not pinned down from the notes):** none of the requested statements; Fan-Sun 4.1 (`n = 4`)
is the case `k = 3` of `FanSun61`-type bounds with `c ≤ 2` and is not stated separately.

**Expected axioms.** None used by definitions; downstream theorems: `propext`, `Classical.choice`,
`Quot.sound`.
-/

namespace LRSpectrumFull
namespace SpectrumLaws

/-- `S̃(n)` of Giri-Kravitz for `n = k + 1` speeds: the values of `ML v` over all speed vectors
with nonzero integer entries (equivalently, over the one-dimensional proper subtori of `(ℝ/ℤ)^n`). -/
def nSpec (k : ℕ) : Set ℝ :=
  {x | ∃ v : Fin (k + 1) → ℤ, (∀ i, v i ≠ 0) ∧ ML v = x}

/-- The set of accumulation points of `S ⊆ ℝ` (two-sided, as `acc(S)` in Giri-Kravitz §1.3). -/
def accPts (S : Set ℝ) : Set ℝ :=
  {x | ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, y ≠ x ∧ |y - x| < ε}

/-- **Kravitz's Loneliness Spectrum Conjecture** (arXiv 1912.06034, Conjecture 1.2) for `n = k + 1`
speeds: for positive integers `v_1, …, v_n`, either `ML = s/(ns+1)` for some `s ∈ ℕ` (here `s ≥ 1`),
or `ML ≥ 1/n`.  (Known false for `n = 4, 6, 7`; `SpectrumLaws.KravitzFails` refutes it for every
`n ≡ 1 (mod 6)`, `n ≥ 7`.) -/
def KravitzConj (k : ℕ) : Prop :=
  ∀ v : Fin (k + 1) → ℤ, (∀ i, 0 < v i) →
    (∃ s : ℕ, 1 ≤ s ∧ ML v = (s : ℝ) / (((k : ℝ) + 1) * s + 1)) ∨ 1 / ((k : ℝ) + 1) ≤ ML v

/-- **Fan-Sun, Amended Loneliness Spectrum Conjecture** (arXiv 2306.10417v2, Conjecture 1.3) for
`n = k + 1` speeds: for positive integers `v_1, …, v_n`, either `ML = s/(ns + c)` for some `s, c ∈ ℕ`
with `c ≤ n` (here `s, c ≥ 1`), or `ML ≥ 1/n`.  Open for `n ≥ 8` in the literature read
. -/
def FanSun13 (k : ℕ) : Prop :=
  ∀ v : Fin (k + 1) → ℤ, (∀ i, 0 < v i) →
    (∃ s c : ℕ, 1 ≤ s ∧ 1 ≤ c ∧ c ≤ k + 1 ∧ ML v = (s : ℝ) / (((k : ℝ) + 1) * s + c)) ∨
      1 / ((k : ℝ) + 1) ≤ ML v

/-- **Fan-Sun, Conjecture 6.1** (arXiv 2306.10417v2) for `n = k + 1` speeds: as `FanSun13` with the
sharper bound `c ≤ n/2`, written `2 c ≤ n`. -/
def FanSun61 (k : ℕ) : Prop :=
  ∀ v : Fin (k + 1) → ℤ, (∀ i, 0 < v i) →
    (∃ s c : ℕ, 1 ≤ s ∧ 1 ≤ c ∧ 2 * c ≤ k + 1 ∧ ML v = (s : ℝ) / (((k : ℝ) + 1) * s + c)) ∨
      1 / ((k : ℝ) + 1) ≤ ML v

/-- **Giri-Kravitz, Conjecture 1.5** (arXiv 2304.01462): for every `n ≥ 2`, `acc(S(n)) = S(n-1)`.
Written for `n = k + 2` with `S̃ = nSpec` (see the module docstring for why `S̃` may replace `S`). -/
def GiriKravitzConj15 : Prop :=
  ∀ k : ℕ, accPts (nSpec (k + 1)) = nSpec k

/-- The loneliness of the subtorus `π(A ℝ^d) ⊆ (ℝ/ℤ)^n` spanned by the integer columns of
`A : Fin n → Fin d → ℤ`: `sup_x min_i ‖(A x)_i‖`.  Giri-Kravitz's `D(T)` is `1/2` minus this value. -/
noncomputable def subtorusML {n d : ℕ} (A : Fin n → Fin d → ℤ) : ℝ :=
  ⨆ x : Fin d → ℝ, ⨅ i : Fin n, nearestIntDist (∑ j, (A i j : ℝ) * x j)

/-- `S̃_d(n)`: values of `subtorusML A` over the `d`-dimensional proper subtori of `(ℝ/ℤ)^n`.
A `d`-dimensional subtorus is `π(W)` for a rational subspace `W` of dimension `d`; `A` is a matrix whose
columns are an integer basis of `W` (linear independence over `ℝ`).  *Proper* is the literal
condition of Giri-Kravitz §1.4: the subtorus is not contained in the union of the coordinate
hyperplanes, i.e. some point of it has no integer coordinate. -/
def subSpec (d n : ℕ) : Set ℝ :=
  {y | ∃ A : Fin n → Fin d → ℤ,
      LinearIndependent ℝ (fun j : Fin d => fun i : Fin n => (A i j : ℝ)) ∧
      (∃ x : Fin d → ℝ, ∀ i : Fin n, (∑ j, (A i j : ℝ) * x j) ∉ Set.range (Int.cast : ℤ → ℝ)) ∧
      subtorusML A = y}

/-- **Giri-Kravitz, Problem 1.6** (arXiv 2304.01462), stated as its affirmative answer (which the
authors say they suspect): `S_k(n) = S_{k-l}(n-l)` for all `1 ≤ l < k ≤ n`.  Here `k ↦ d`. -/
def GiriKravitzProblem16 : Prop :=
  ∀ l d n : ℕ, 1 ≤ l → l < d → d ≤ n → subSpec d n = subSpec (d - l) (n - l)

/-- **Kravitz, Conjecture 8.3** (arXiv 1912.06034): for every `n ≥ 4` there is `f_n : ℕ → ℕ` such that
for positive integers `v_1 < ⋯ < v_n` with `v_n > f_n(v_{n-1})`, either `ML = s/(ns+1)` for some
`s ∈ ℕ` (here `s ≥ 1`) or `ML ≥ 1/n`.  Written for `n = k + 1`, `k ≥ 3`; `v_{n-1} = v (k-1)`,
`v_n = v k`. -/
def KravitzConj83 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ f : ℕ → ℕ, ∀ v : Fin (k + 1) → ℤ, (∀ i, 0 < v i) → StrictMono v →
    ((f (v ⟨k - 1, by omega⟩).toNat : ℕ) : ℤ) < v (Fin.last k) →
      (∃ s : ℕ, 1 ≤ s ∧ ML v = (s : ℝ) / (((k : ℝ) + 1) * s + 1)) ∨ 1 / ((k : ℝ) + 1) ≤ ML v

/-- **Kravitz, Conjecture 11.4** (arXiv 1912.06034): if `v_1, …, v_n` are positive integers (`n ≥ 2`)
all `≤ 1.501 n`, then `ML ≠ 3/(3n+2)`.  Written for `n = k + 1`, `k ≥ 1`, with `1.501 n` as
`1000 v ≤ 1501 n`. -/
def KravitzConj114 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ v : Fin (k + 1) → ℤ, (∀ i, 0 < v i) →
    (∀ i, 1000 * v i ≤ 1501 * ((k : ℤ) + 1)) → ML v ≠ 3 / (3 * ((k : ℝ) + 1) + 2)

end SpectrumLaws
end LRSpectrumFull
