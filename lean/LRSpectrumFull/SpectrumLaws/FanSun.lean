import LRSpectrumFull.SpectrumLaws.Statements
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# SpectrumLaws.FanSun: reformulations and consequences of the Fan-Sun conjectures

Source of truth: internal report D §1 (Propositions 1-3), checked against the exact statements in
the Fan-Sun paper (arXiv 2306.10417v2) (Conjectures 1.3, 6.1).

**UNCONDITIONAL (pure arithmetic on a value `b/q` in lowest terms with `b/q < 1/n`):**
* `repr_iff_bound` (internal report D Prop. 1, general bound `C`): `b/q = s/(ns + c)` for some `s, c ≥ 1`,
  `c ≤ C`  ⟺  `q ≤ n b + C`.  The least admissible `c` is the excess `q - n b`.
* `fanSun13_value_iff`: the case `C = n` (Conjecture 1.3 for this value) ⟺ `q ≤ n (b+1)`.
* `fanSun61_value_iff`: the case `2c ≤ n` (Conjecture 6.1 for this value) ⟺ `q ≤ n b + n/2`.
* `le_iff_real`: `q ≤ n (b+1)` ⟺ `1/n - 1/q ≤ b/q` (so Conj. 1.3 at this value ⟺ `ML ≥ 1/n - 1/q`).
* `violation_bounds` (internal report D Prop. 2, arithmetic part): if `1/(n+1) ≤ b/q` and `q > n(b+1)` (a
  violation of 1.3), then `b ≥ n + 1` and `q ≥ (n+1)^2`.

**CONDITIONAL (hypothesis `FanSun13 k`, i.e. Fan-Sun Conjecture 1.3 for `n = k + 1` speeds):**
* `fanSun_gap` (internal report D Prop. 3): no set of `n` positive speeds has
  `1/(n+1) < ML < (n+1)/(n(n+2))`.
* `fanSun_violation_bounds`: a set with `1/(n+1) ≤ ML = b/q < 1/n` (lowest terms) and value not of
  Fan-Sun form forces `b ≥ n+1`, `q ≥ (n+1)^2` (UNCONDITIONAL; it says what a counterexample to
  `FanSun13` must look like).

Not formalised: the bound `max V ≥ ⌈(n+1)^2/2⌉` (needs the contact lemma `q ∣ v + v'`, P5 Lemma 1, not
in Lean) and the divisibility condition "V contains a multiple of every `2 ≤ m ≤ n`".

**Expected axioms.** `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace LRSpectrumFull
namespace SpectrumLaws

/-- **internal report D Proposition 1 (general bound `C`).**  For `b ≥ 1`, `gcd(b, q) = 1`, `n b < q`:
`b/q = s/(ns+c)` with `s, c ≥ 1`, `c ≤ C` iff `q ≤ n b + C`. -/
theorem repr_iff_bound {n b q C : ℕ} (hb : 1 ≤ b) (hcop : Nat.Coprime b q) (hlt : n * b < q) :
    (∃ s c : ℕ, 1 ≤ s ∧ 1 ≤ c ∧ c ≤ C ∧ (b : ℝ) / (q : ℝ) = (s : ℝ) / ((n : ℝ) * s + c)) ↔
      q ≤ n * b + C := by
  have hq0 : 0 < q := by omega
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  constructor
  · rintro ⟨s, c, hs, hc1, hcC, heq⟩
    have hden : ((n : ℝ) * s + c) ≠ 0 := by
      have : (1 : ℝ) ≤ c := by exact_mod_cast hc1
      have : (0 : ℝ) ≤ (n : ℝ) * s := by positivity
      intro h0
      linarith
    rw [div_eq_div_iff hqR hden] at heq
    have hN : b * (n * s + c) = s * q := by exact_mod_cast heq
    have hdvd : b ∣ s * q := ⟨n * s + c, hN.symm⟩
    have hbs : b ∣ s := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd
    obtain ⟨g, rfl⟩ := hbs
    have hb0 : 0 < b := by omega
    have h2 : b * (n * (b * g) + c) = b * (g * q) := by rw [hN, Nat.mul_assoc]
    have h3 : n * (b * g) + c = g * q := Nat.eq_of_mul_eq_mul_left hb0 h2
    have hg1 : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with h | h
      · rw [h, Nat.mul_zero] at hs
        omega
      · exact h
    by_contra hq
    have hq' : n * b + C + 1 ≤ q := by omega
    have hA : g * (n * b + C + 1) ≤ g * q := Nat.mul_le_mul_left g hq'
    have hB : 1 * C ≤ g * C := Nat.mul_le_mul_right C hg1
    nlinarith [hA, hB, h3, hcC, hg1]
  · intro hle
    refine ⟨b, q - n * b, hb, by omega, by omega, ?_⟩
    have hc : n * b + (q - n * b) = q := by omega
    have hcR : (n : ℝ) * (b : ℝ) + ((q - n * b : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast hc
    rw [hcR]

/-- Fan-Sun Conjecture 1.3 at a single value `b/q < 1/n` (lowest terms) is `q ≤ n (b + 1)`. -/
theorem fanSun13_value_iff {n b q : ℕ} (hb : 1 ≤ b) (hcop : Nat.Coprime b q) (hlt : n * b < q) :
    (∃ s c : ℕ, 1 ≤ s ∧ 1 ≤ c ∧ c ≤ n ∧ (b : ℝ) / (q : ℝ) = (s : ℝ) / ((n : ℝ) * s + c)) ↔
      q ≤ n * (b + 1) := by
  rw [repr_iff_bound hb hcop hlt, Nat.mul_add, Nat.mul_one]

/-- Fan-Sun Conjecture 6.1 at a single value `b/q < 1/n` (lowest terms) is `q ≤ n b + n/2`. -/
theorem fanSun61_value_iff {n b q : ℕ} (hb : 1 ≤ b) (hcop : Nat.Coprime b q) (hlt : n * b < q) :
    (∃ s c : ℕ, 1 ≤ s ∧ 1 ≤ c ∧ 2 * c ≤ n ∧ (b : ℝ) / (q : ℝ) = (s : ℝ) / ((n : ℝ) * s + c)) ↔
      q ≤ n * b + n / 2 := by
  rw [← repr_iff_bound (C := n / 2) hb hcop hlt]
  constructor
  · rintro ⟨s, c, h1, h2, h3, h4⟩
    exact ⟨s, c, h1, h2, by omega, h4⟩
  · rintro ⟨s, c, h1, h2, h3, h4⟩
    exact ⟨s, c, h1, h2, by omega, h4⟩

/-- `q ≤ n (b+1)` iff `1/n - 1/q ≤ b/q` (for `n, q > 0`). -/
theorem le_iff_real {n b q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    q ≤ n * (b + 1) ↔ 1 / (n : ℝ) - 1 / (q : ℝ) ≤ (b : ℝ) / (q : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have e : (b : ℝ) / (q : ℝ) + 1 / (q : ℝ) = ((b : ℝ) + 1) / (q : ℝ) := (add_div _ _ _).symm
  have iff1 : 1 / (n : ℝ) - 1 / (q : ℝ) ≤ (b : ℝ) / (q : ℝ) ↔ 1 / (n : ℝ) ≤ ((b : ℝ) + 1) / (q : ℝ) := by
    rw [← e]
    constructor <;> intro h <;> linarith
  rw [iff1, div_le_div_iff₀ hnR hqR]
  constructor
  · intro h
    have h' : (q : ℝ) ≤ (n : ℝ) * ((b : ℝ) + 1) := by exact_mod_cast h
    linarith
  · intro h
    have h' : (q : ℝ) ≤ (n : ℝ) * ((b : ℝ) + 1) := by linarith
    exact_mod_cast h'

/-- **internal report D Proposition 2 (arithmetic part).**  If `1/(n+1) ≤ b/q` and `q > n (b+1)` (a violation of
Conjecture 1.3 at the value `b/q`), then `b ≥ n + 1` and `q ≥ (n+1)^2`. -/
theorem violation_bounds {n b q : ℕ} (hq : 0 < q) (hlow : 1 / ((n : ℝ) + 1) ≤ (b : ℝ) / (q : ℝ))
    (hviol : n * (b + 1) < q) : n + 1 ≤ b ∧ (n + 1) ^ 2 ≤ q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff₀ (by positivity) hqR] at hlow
  have hlowR : (q : ℝ) ≤ (b : ℝ) * ((n : ℝ) + 1) := by linarith
  have hlowN : q ≤ b * (n + 1) := by exact_mod_cast hlowR
  have hb : n + 1 ≤ b := by nlinarith [hlowN, hviol]
  refine ⟨hb, ?_⟩
  have hP : n * (n + 2) ≤ n * (b + 1) := Nat.mul_le_mul_left n (by omega)
  nlinarith [hP, hviol]

/-- **internal report D Proposition 3, CONDITIONAL on `FanSun13 k`.**  If Fan-Sun's Conjecture 1.3 holds for
`n = k + 1` speeds, no set of `n` positive speeds has `1/(n+1) < ML < (n+1)/(n(n+2))`. -/
theorem fanSun_gap {k : ℕ} (hFS : FanSun13 k) (v : Fin (k + 1) → ℤ) (hv : ∀ i, 0 < v i) :
    ¬ (1 / ((k : ℝ) + 2) < ML v ∧ ML v < ((k : ℝ) + 2) / (((k : ℝ) + 1) * ((k : ℝ) + 3))) := by
  rintro ⟨h1, h2⟩
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hτ : ((k : ℝ) + 2) / (((k : ℝ) + 1) * ((k : ℝ) + 3)) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rcases hFS v hv with ⟨s, c, hs, hc1, hcn, he⟩ | hge
  · rw [he] at h1 h2
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc1
    have hcnR : (c : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hcn
    have hks : (0 : ℝ) ≤ ((k : ℝ) + 1) * (s : ℝ) := by positivity
    have hD : (0 : ℝ) < ((k : ℝ) + 1) * s + c := by linarith
    rw [div_lt_div_iff₀ (by positivity) hD] at h1
    rw [div_lt_div_iff₀ hD (by positivity)] at h2
    -- h1 : 1 * ((k+1) s + c) < s * (k+2), i.e. c < s
    have hcs : (c : ℝ) < (s : ℝ) := by linarith
    have hcsN : c < s := by exact_mod_cast hcs
    have hcs1 : (c : ℝ) + 1 ≤ (s : ℝ) := by
      have : c + 1 ≤ s := hcsN
      exact_mod_cast this
    have hP : ((k : ℝ) + 1) * ((c : ℝ) + 1) ≤ ((k : ℝ) + 1) * (s : ℝ) :=
      mul_le_mul_of_nonneg_left hcs1 (by positivity)
    nlinarith [h2, hP, hcnR]
  · linarith

/-- **What a counterexample to `FanSun13 k` must look like** (UNCONDITIONAL).  If `ML v = b/q` in
lowest terms with `1/(n+1) ≤ ML v < 1/n` and the value is not of Fan-Sun form `s/(ns+c)`, `c ≤ n`,
then `b ≥ n + 1` and `q ≥ (n+1)^2` (`n = k + 1`). -/
theorem fanSun_violation_bounds {k b q : ℕ} (v : Fin (k + 1) → ℤ) (hb : 1 ≤ b)
    (hcop : Nat.Coprime b q) (hq : 0 < q) (hval : ML v = (b : ℝ) / (q : ℝ))
    (hlow : 1 / ((k : ℝ) + 2) ≤ ML v) (hhigh : ML v < 1 / ((k : ℝ) + 1))
    (hnot : ¬ ∃ s c : ℕ, 1 ≤ s ∧ 1 ≤ c ∧ c ≤ k + 1 ∧
      ML v = (s : ℝ) / (((k : ℝ) + 1) * s + c)) :
    k + 2 ≤ b ∧ (k + 2) ^ 2 ≤ q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [hval] at hlow hhigh
  -- `b/q < 1/(k+1)` gives `(k+1) b < q`
  rw [div_lt_div_iff₀ hqR (by positivity)] at hhigh
  have hltR : ((k : ℝ) + 1) * (b : ℝ) < (q : ℝ) := by linarith
  have hlt : (k + 1) * b < q := by exact_mod_cast hltR
  have hviol : (k + 1) * (b + 1) < q := by
    by_contra hcon
    have hle : q ≤ (k + 1) * (b + 1) := by omega
    apply hnot
    obtain ⟨s, c, h1, h2, h3, h4⟩ := (fanSun13_value_iff hb hcop hlt).2 hle
    refine ⟨s, c, h1, h2, h3, ?_⟩
    rw [hval, h4]
    push_cast <;> ring
  have hlow' : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ (b : ℝ) / (q : ℝ) := by
    have e : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast <;> ring
    rw [e]
    exact hlow
  have := violation_bounds (n := k + 1) hq hlow' hviol
  exact this

end SpectrumLaws
end LRSpectrumFull
