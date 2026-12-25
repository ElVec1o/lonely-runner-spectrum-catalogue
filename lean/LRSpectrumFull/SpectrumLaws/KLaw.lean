import LRSpectrumFull.SpectrumLaws.KTable1
import LRSpectrumFull.SpectrumLaws.KTable2
import LRSpectrumFull.SpectrumLaws.KTable3
import LRSpectrumFull.SpectrumLaws.KTable4
import LRSpectrumFull.SpectrumLaws.KTable5
import LRSpectrumFull.SpectrumLaws.KTable6
import LRSpectrumFull.SpectrumLaws.KravitzFails
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Set

/-!
# SpectrumLaws.KLaw: the one-entry excess function `K(n)` (internal report F Lemma A) and conjecture C1

**What is proved (UNCONDITIONAL).**
* `betaC_eq_betaFam`: the computable `β` of `KDefs` is Theorem V's `betaFam` (for `N/2 < r ≤ N`).
* `family_value_reduced`: for every admissible one-entry dilation (`n/2 < r < n`, `m ≥ 2`,
  `m(s-1) < β < ms`), `ML([n] \ {r} ∪ {mr}) = b/q` in lowest terms with `q = n b + famExc n r m` and
  `famExc n r m ≤ Kc n`: so `Kc n` bounds the Fan-Sun excess `q - n b` of every such value, i.e.
  `Kc n` is internal report F's `K(n)` (the `r = n` members have excess `1 ≤ Kc n`).
* `Kc_table` (Lemma A(c), the arithmetic part, by 18 `decide +kernel` range checks in `KTable1..6`):
  for `2 ≤ n ≤ 211`, `Kc n = Kformula n`, i.e. `K(n) = 1` unless `n ≡ 1 (mod 6)`, and
  `K(n) = (p - 1)/2` when `n ≡ 1 (mod 6)`, with `p` the least prime not dividing `n - 1`
  (`lemmaA`, which also proves the primality/minimality of `p` from `beta_least_prime`).
* `first_exception`: `Kc 212 = 3 ≠ Kformula 212 = 1`; `Kc 211 = 5`.
* `Kc_attained_mod6`: for `n ≡ 1 (mod 6)`, `7 ≤ n ≤ 211`, the value `K(n)` is attained as the excess of
  an explicit Theorem V value (the `s = 2` member of `KravitzFails`).
* `famExc_pos`, `famExc_two_le`, `family_fanSun61` (internal report D Proposition 4): every admissible one-entry
  dilation value has excess between `1` and `n/2`, so it satisfies Fan-Sun's Conjecture 6.1 (and 1.3).

**What is only stated.** `C1Statement` (internal report F conjecture C1: every `n`-set with `ML < 1/n` has
Fan-Sun excess at most `K(n)`, for `n ∉ {4, 6}`) is a `def … : Prop`, NOT a theorem.

**Source of truth.** internal report F §2.1-2.2 (Lemma A), §2.4; Lean Theorem V
(`Sext6/Gap/Value.lean`).  **Expected axioms.** `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace LRSpectrumFull
namespace SpectrumLaws

open LRSpectrumFull.Sext6.Gap

/-! ### The bridge `betaC = betaFam` -/

theorem betaC_eq_betaFam {N r : ℕ} (hN : 2 ≤ N) (hr1 : N < 2 * r) (hr2 : r ≤ N) :
    betaC N r = betaFam N r := by
  have hS := spec_betaFam (m := 2) hN hr1 hr2 le_rfl
  obtain ⟨h1, h2, h3⟩ := betaC_spec hr1 hr2
  exact le_antisymm (h3 _ hS.hb1 hS.hb2) (hS.hb3 _ h1 h2)

/-! ### Lemma A, arithmetic part (`2 ≤ n ≤ 211`) -/

theorem Kc_table {n : ℕ} (h2 : 2 ≤ n) (h211 : n ≤ 211) : Kc n = Kformula n := by
  by_cases c1 : n < 82
  · exact of_chkK ktab1a (by omega) (by omega)
  by_cases c2 : n < 103
  · exact of_chkK ktab1b (by omega) (by omega)
  by_cases c3 : n < 118
  · exact of_chkK ktab1c (by omega) (by omega)
  by_cases c4 : n < 129
  · exact of_chkK ktab2a (by omega) (by omega)
  by_cases c5 : n < 139
  · exact of_chkK ktab2b (by omega) (by omega)
  by_cases c6 : n < 148
  · exact of_chkK ktab2c (by omega) (by omega)
  by_cases c7 : n < 156
  · exact of_chkK ktab3a (by omega) (by omega)
  by_cases c8 : n < 163
  · exact of_chkK ktab3b (by omega) (by omega)
  by_cases c9 : n < 169
  · exact of_chkK ktab3c (by omega) (by omega)
  by_cases c10 : n < 175
  · exact of_chkK ktab4a (by omega) (by omega)
  by_cases c11 : n < 181
  · exact of_chkK ktab4b (by omega) (by omega)
  by_cases c12 : n < 186
  · exact of_chkK ktab4c (by omega) (by omega)
  by_cases c13 : n < 191
  · exact of_chkK ktab5a (by omega) (by omega)
  by_cases c14 : n < 196
  · exact of_chkK ktab5b (by omega) (by omega)
  by_cases c15 : n < 200
  · exact of_chkK ktab5c (by omega) (by omega)
  by_cases c16 : n < 205
  · exact of_chkK ktab6a (by omega) (by omega)
  by_cases c17 : n < 209
  · exact of_chkK ktab6b (by omega) (by omega)
  exact of_chkK ktab6c (by omega) (by omega)

/-- **Lemma A (internal report F §2.2(c)), `2 ≤ n ≤ 211`.**  `K(n) = 1` unless `n ≡ 1 (mod 6)`; if
`n ≡ 1 (mod 6)` then `K(n) = (p-1)/2` where `p = betaFam n (n-1)` is the least prime not dividing
`n - 1`. -/
theorem lemmaA {n : ℕ} (h2 : 2 ≤ n) (h211 : n ≤ 211) :
    (n % 6 ≠ 1 → Kc n = 1) ∧
      (n % 6 = 1 → 7 ≤ n → Kc n = (betaFam n (n - 1) - 1) / 2 ∧ Nat.Prime (betaFam n (n - 1)) ∧
        ¬ betaFam n (n - 1) ∣ n - 1 ∧ ∀ q : ℕ, Nat.Prime q → q < betaFam n (n - 1) → q ∣ n - 1) := by
  have hT := Kc_table h2 h211
  refine ⟨fun h => ?_, fun h h7 => ?_⟩
  · rw [hT]
    unfold Kformula
    rw [if_neg h]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hk]
    have hb : betaC (k + 1) k = betaFam (k + 1) k := betaC_eq_betaFam (by omega) (by omega) (by omega)
    obtain ⟨hp, hnd, hmin⟩ := beta_least_prime (k := k) (by omega)
    refine ⟨?_, hp, hnd, hmin⟩
    rw [hT]
    unfold Kformula
    rw [if_pos h, hk, hb]

/-- **The first exception to Lemma A's closed form is `n = 212`**, and `K(211) = 5`. -/
theorem first_exception :
    Kc 212 = 3 ∧ Kformula 212 = 1 ∧ Kc 211 = 5 ∧ ∀ n, 2 ≤ n → n ≤ 211 → Kc n = Kformula n :=
  ⟨Kc_212, Kformula_212, Kc_211, fun _ h2 h211 => Kc_table h2 h211⟩

/-! ### `Kc` is the largest excess of the Theorem V family -/

/-- **Reduced form of an admissible Theorem V value.**  For `n = k + 1`, `n/2 < r < n`, `m ≥ 2`,
`m(s-1) < β < ms` (`s = n + 1 - r`, `β = betaC n r`): `ML(vFam k r m) = b/q` with `gcd(b, q) = 1`,
`q = n b + famExc n r m`, and `famExc n r m ≤ Kc n`.  So the Fan-Sun excess `q - n b` of every
admissible one-entry dilation value is at most `Kc n`. -/
theorem family_value_reduced {k n r m : ℕ} (hk : k + 1 = n) (hr1 : n < 2 * r) (hr2 : r < n)
    (hm : 2 ≤ m) (hlo : m * (n - r) < betaC n r) (hhi : betaC n r < m * (n + 1 - r)) :
    ∃ b q : ℕ, 0 < q ∧ 0 < b ∧ Nat.Coprime b q ∧ ML (vFam k r m) = (b : ℝ) / (q : ℝ) ∧
      q = n * b + famExc n r m ∧ famExc n r m ≤ Kc n := by
  have hN : 2 ≤ n := by omega
  have hK := famExc_le_Kc hr1 hr2 hm hlo hhi
  have hβ : betaC n r = betaFam n r := betaC_eq_betaFam hN hr1 (by omega)
  have hv := theoremV_alt hk hN hr1 (by omega) hm
  have hs : sFam n r = n + 1 - r := rfl
  rw [hs, ← hβ, min_eq_left (Nat.le_of_lt hhi)] at hv
  unfold famExc at hK ⊢
  set β := betaC n r with hB
  -- `g = gcd(m, β) = gcd(m, mr + β)`
  have hm0 : 0 < m := by omega
  have hgeq : Nat.gcd m (m * r + β) = Nat.gcd m β := Nat.gcd_mul_left_add_right m β r
  set g := Nat.gcd m β with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left β hm0
  have hgm : g ∣ m := Nat.gcd_dvd_left m β
  have hgb : g ∣ β := Nat.gcd_dvd_right m β
  have hgq : g ∣ m * r + β := Nat.dvd_add (Nat.dvd_trans hgm (Nat.dvd_mul_right m r)) hgb
  have hgX : g ∣ β - m * (n - r) := Nat.dvd_sub hgb (Nat.dvd_trans hgm (Nat.dvd_mul_right m (n - r)))
  refine ⟨m / g, (m * r + β) / g, ?_, ?_, ?_, ?_, ?_, hK⟩
  · -- `0 < q`
    exact Nat.div_pos_iff.2 ⟨hg0, Nat.le_of_dvd (by omega) hgq⟩
  · -- `0 < b`
    exact Nat.div_pos_iff.2 ⟨hg0, Nat.le_of_dvd hm0 hgm⟩
  · -- coprime
    have hc := Nat.coprime_div_gcd_div_gcd (m := m) (n := m * r + β)
      (Nat.gcd_pos_of_pos_left _ hm0)
    rw [hgeq] at hc
    exact hc
  · -- the value
    rw [hv]
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    rw [Nat.cast_div hgm hgR, Nat.cast_div hgq hgR, div_div_div_cancel_right₀ hgR]
  · -- `q = n b + e`
    have hX : m * (n - r) + m * r = n * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hr2), Nat.mul_comm]
    have hsum : m * r + β = n * m + (β - m * (n - r)) := by omega
    apply Nat.eq_of_mul_eq_mul_left hg0
    rw [Nat.mul_add, Nat.mul_div_cancel' hgq, Nat.mul_div_cancel' hgX]
    have e1 : g * (n * (m / g)) = n * (g * (m / g)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm g n, Nat.mul_assoc]
    rw [e1, Nat.mul_div_cancel' hgm]
    exact hsum

/-- The excess of an admissible family value is positive. -/
theorem famExc_pos {n r m : ℕ} (hm : 2 ≤ m) (hlo : m * (n - r) < betaC n r) : 0 < famExc n r m := by
  unfold famExc
  have hm0 : 0 < m := by omega
  have hg0 : 0 < Nat.gcd m (betaC n r) := Nat.gcd_pos_of_pos_left _ hm0
  have hgX : Nat.gcd m (betaC n r) ∣ betaC n r - m * (n - r) :=
    Nat.dvd_sub (Nat.gcd_dvd_right m _) (Nat.dvd_trans (Nat.gcd_dvd_left m _) (Nat.dvd_mul_right m (n - r)))
  exact Nat.div_pos_iff.2 ⟨hg0, Nat.le_of_dvd (by omega) hgX⟩

/-- **internal report D Proposition 4 in Lean.**  The excess of an admissible family value is at most `n/2`:
`2 · famExc n r m ≤ n` (proof: `s (β - m(s-1)) < β ≤ r + 1 ≤ n`, `s ≥ 2`). -/
theorem famExc_two_le {n r m : ℕ} (hr1 : n < 2 * r) (hr2 : r < n) (hm : 2 ≤ m)
    (hlo : m * (n - r) < betaC n r) (hhi : betaC n r < m * (n + 1 - r)) : 2 * famExc n r m ≤ n := by
  have hβle : betaC n r ≤ r + 1 :=
    (betaC_spec hr1 (Nat.le_of_lt hr2)).2.2 (r + 1) (by omega)
      (by rw [Nat.gcd_self_add_left, Nat.gcd_one_left])
  unfold famExc
  obtain ⟨d, hd⟩ : ∃ d, d = n - r := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by omega
  have hs : n + 1 - r = d + 1 := by omega
  rw [← hd] at hlo ⊢
  rw [hs] at hhi
  obtain ⟨κ, hκ⟩ : ∃ κ, betaC n r = m * d + κ := ⟨betaC n r - m * d, by omega⟩
  have hsub : betaC n r - m * d = κ := by omega
  rw [hsub]
  have e1 : m * (d + 1) = m * d + m := by rw [Nat.mul_add, Nat.mul_one]
  rw [e1] at hhi
  have hκm : κ < m := by omega
  have h3 : d * κ < d * m := Nat.mul_lt_mul_of_pos_left hκm (by omega)
  have e2 : (d + 1) * κ = d * κ + κ := by rw [Nat.add_mul, Nat.one_mul]
  have h4 : 2 * κ ≤ (d + 1) * κ := Nat.mul_le_mul_right κ (by omega)
  have e3 : d * m = m * d := Nat.mul_comm d m
  have h5 : κ / Nat.gcd m (betaC n r) ≤ κ := Nat.div_le_self κ _
  omega

/-- **Every admissible one-entry dilation value satisfies Fan-Sun's Conjecture 6.1** (hence 1.3):
it is `s/(ns + c)` with `s, c ≥ 1`, `2c ≤ n`. -/
theorem family_fanSun61 {k n r m : ℕ} (hk : k + 1 = n) (hr1 : n < 2 * r) (hr2 : r < n)
    (hm : 2 ≤ m) (hlo : m * (n - r) < betaC n r) (hhi : betaC n r < m * (n + 1 - r)) :
    ∃ s c : ℕ, 1 ≤ s ∧ 1 ≤ c ∧ 2 * c ≤ n ∧ ML (vFam k r m) = (s : ℝ) / ((n : ℝ) * s + c) := by
  obtain ⟨b, q, -, hb, -, hv, hqe, -⟩ := family_value_reduced hk hr1 hr2 hm hlo hhi
  refine ⟨b, famExc n r m, hb, famExc_pos hm hlo, famExc_two_le hr1 hr2 hm hlo hhi, ?_⟩
  rw [hv, hqe]
  push_cast <;> ring

/-- **`K(n)` is attained for `n ≡ 1 (mod 6)`, `7 ≤ n ≤ 211`:** the `s = 2` member
`[n] \ {n-1} ∪ {((p+1)/2)(n-1)}` has value `b/q` in lowest terms with excess `q - n b = Kc n`. -/
theorem Kc_attained_mod6 {k : ℕ} (hk0 : 0 < k) (h6 : 6 ∣ k) (h211 : k + 1 ≤ 211) :
    ∃ j : ℕ, Nat.Coprime (j + 2) ((k + 1) * (j + 2) + (j + 1)) ∧
      ML (vFam k k (j + 2)) =
        ((j + 2 : ℕ) : ℝ) / (((k + 1) * (j + 2) + (j + 1) : ℕ) : ℝ) ∧
      ((k + 1) * (j + 2) + (j + 1)) - (k + 1) * (j + 2) = Kc (k + 1) := by
  obtain ⟨j, hj1, hj, hv⟩ := kravitz_family hk0 h6
  have hk6 : 6 ≤ k := Nat.le_of_dvd hk0 h6
  have hmod : (k + 1) % 6 = 1 := by omega
  obtain ⟨hKc, -⟩ := (lemmaA (n := k + 1) (by omega) h211).2 hmod (by omega)
  have hk' : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  rw [hk', hj] at hKc
  refine ⟨j, kravitz_coprime k j, ?_, ?_⟩
  · rw [hv]
    push_cast <;> ring
  · rw [hKc]
    omega

/-! ### Conjecture C1 (statement only) -/

/-- The Fan-Sun excess of a positive rational value `x = b/q` (`gcd(b,q) = 1`) relative to `1/n`:
`q - n b`, read off from `x : ℚ` through `Rat.num`/`Rat.den` (lowest terms by construction). -/
def ratExcess (n : ℕ) (x : ℚ) : ℤ := (x.den : ℤ) - (n : ℤ) * x.num

/-- **internal report F conjecture C1** (CONJECTURE, stated, NOT proved): for `n ∉ {4, 6}`, every set of `n`
distinct positive integer speeds with `ML < 1/n` has Fan-Sun excess at most `K(n) = Kc n`.
(`ML` of such a set is rational, Kravitz Prop 4.1; the statement quantifies over a rational `x` with
`ML v = x`.)  Written for `n = k + 1`. -/
def C1Statement : Prop :=
  ∀ k : ℕ, 1 ≤ k → k + 1 ≠ 4 → k + 1 ≠ 6 →
    ∀ v : Fin (k + 1) → ℤ, Function.Injective v → (∀ i, 0 < v i) →
      ∀ x : ℚ, ML v = (x : ℝ) → (x : ℝ) < 1 / ((k : ℝ) + 1) → ratExcess (k + 1) x ≤ (Kc (k + 1) : ℤ)

end SpectrumLaws
end LRSpectrumFull
