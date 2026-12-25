import LRSpectrumFull.SpectrumLaws.Statements
import LRSpectrumFull.Sext6.Gap.Cor

/-!
# SpectrumLaws.KravitzFails: Kravitz's original spectrum conjecture fails for every `n ≡ 1 (mod 6)`

**Statement (UNCONDITIONAL).**  Let `n = k + 1` with `n ≡ 1 (mod 6)`, `n ≥ 7` (Lean: `0 < k`, `6 ∣ k`).
Let `p = betaFam n (n-1)`, the least integer `≥ 2` coprime to `n - 1`; it is the least prime not
dividing `n - 1` (`beta_least_prime`), and `p ≥ 5`, `p` odd (`beta_ge_five_odd`).  Put `p = 2j + 3`
(`j ≥ 1`) and `m = (p+1)/2 = j + 2`.  Then the speed set `V = [n] \ {n-1} ∪ {m (n-1)}`
(`vFam k k m`, Theorem V family with `r = n - 1`, `s = 2`) has
  `ML V = (j+2)/((j+2) n + (j+1)) = (p+1)/((p+1)(n-1) + 2p)`        (`kravitz_family`, `kravitz_value_p`),
in lowest terms (`kravitz_coprime`), with Fan-Sun excess `q - n b = j + 1 = (p-1)/2 ≥ 2`
(`kravitz_excess`), `ML V < 1/n`, and `ML V ≠ s/(ns+1)` for every `s ∈ ℕ` (`not_kravitz_form`).
Hence `¬ KravitzConj k` (`kravitz_fails`).  Instances: `n = 7` (`kravitz_fails_7`, `V = {1,2,3,4,5,7,18}`,
`ML = 3/23`, from `corA_c`) and `n = 13` (`kravitz_fails_13`, `ML = 3/41`, from `inst_13_12_3`).

**Source of truth.** internal report F §2.4 item I3 (and Lemma A(a)); the value is Lean
Theorem V (`Sext6/Gap/Value.lean`: `theoremV_alt`), already compiled in the dev tree (2026-11-25).
The values `3/23` (n = 7, Fan-Sun Remark 6.2) and the cases `n = 4, 6, 7` were known; the statement for
all `n ≡ 1 (mod 6)` was not found in the sources read (internal report F §2.4; no priority claim is made).

**Status.** UNCONDITIONAL.  No `sorry`, no `native_decide`, no new axiom.
**Expected axioms.** `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace LRSpectrumFull
namespace SpectrumLaws

open LRSpectrumFull.Sext6.Gap

/-! ### Arithmetic of `β = betaFam (k+1) k` when `6 ∣ k` -/

/-- If `6 ∣ k`, any `β ≥ 2` coprime to `k` is `≥ 5` and odd. -/
theorem beta_ge_five_odd {k β : ℕ} (h6 : 6 ∣ k) (hb1 : k + 1 + 1 ≤ k + β)
    (hb2 : Nat.Coprime β k) : 5 ≤ β ∧ ¬ 2 ∣ β := by
  have h2 : 2 ∣ k := dvd_trans (by norm_num) h6
  have h3 : 3 ∣ k := dvd_trans (by norm_num) h6
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hb2' : 2 ≤ β := by omega
    have hb5 : β < 5 := by omega
    interval_cases β
    · exact absurd (Nat.Coprime.eq_one_of_dvd hb2 h2) (by norm_num)
    · exact absurd (Nat.Coprime.eq_one_of_dvd hb2 h3) (by norm_num)
    · exact absurd (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left (by norm_num : 2 ∣ 4) hb2) h2)
        (by norm_num)
  · intro h2b
    exact absurd (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h2b hb2) h2) (by norm_num)

/-- The specification of `β = betaFam (k+1) k` (Theorem V with `N = k + 1`, `r = k`, `s = 2`). -/
theorem spec_s2 {k : ℕ} (hk : 2 ≤ k) : Spec (k + 1) k 2 (betaFam (k + 1) k) :=
  spec_betaFam (by omega) (by omega) (by omega) le_rfl

/-- `betaFam (k+1) k` is the least prime not dividing `k` (for `k ≥ 2`). -/
theorem beta_least_prime {k : ℕ} (hk : 2 ≤ k) :
    Nat.Prime (betaFam (k + 1) k) ∧ ¬ betaFam (k + 1) k ∣ k ∧
      ∀ q : ℕ, Nat.Prime q → q < betaFam (k + 1) k → q ∣ k := by
  have hS := spec_s2 hk
  have hb1 := hS.hb1
  have hb2 := hS.hb2
  have hb3 := hS.hb3
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.prime_def_lt]
    refine ⟨by omega, fun m hm hmd => ?_⟩
    by_contra hm1
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · rcases hmd with ⟨c, hc⟩
        rw [Nat.zero_mul] at hc
        omega
      · exact hm1 rfl
    · have hc : Nat.Coprime m k := Nat.Coprime.coprime_dvd_left hmd hb2
      have := hb3 m (by omega) hc
      omega
  · intro hd
    have := Nat.Coprime.eq_one_of_dvd hb2 hd
    omega
  · intro q hq hqlt
    by_contra hqk
    have hc : Nat.Coprime q k := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqk
    have hq2 := hq.two_le
    have := hb3 q (by omega) hc
    omega

/-! ### The value of the `s = 2` member -/

/-- **The family value.**  For `0 < k`, `6 ∣ k`: `betaFam (k+1) k = 2j+3` with `j ≥ 1`, and
`ML ([k+1] \ {k} ∪ {(j+2) k}) = (j+2)/((k+1)(j+2) + (j+1))`. -/
theorem kravitz_family {k : ℕ} (hk0 : 0 < k) (h6 : 6 ∣ k) :
    ∃ j : ℕ, 1 ≤ j ∧ betaFam (k + 1) k = 2 * j + 3 ∧
      ML (vFam k k (j + 2)) = ((j : ℝ) + 2) / (((k : ℝ) + 1) * ((j : ℝ) + 2) + ((j : ℝ) + 1)) := by
  have hk6 : 6 ≤ k := Nat.le_of_dvd hk0 h6
  have hS := spec_s2 (k := k) (by omega)
  obtain ⟨h5, hodd⟩ := beta_ge_five_odd h6 hS.hb1 hS.hb2
  obtain ⟨j, hj⟩ : ∃ j, betaFam (k + 1) k = 2 * j + 3 := ⟨(betaFam (k + 1) k - 3) / 2, by omega⟩
  refine ⟨j, by omega, hj, ?_⟩
  have hv := theoremV_alt (k := k) (N := k + 1) (r := k) (m := j + 2) rfl (by omega) (by omega)
    (by omega) (by omega)
  have hs : sFam (k + 1) k = 2 := by unfold sFam; omega
  have hmin : min (2 * j + 3) ((j + 2) * 2) = 2 * j + 3 := min_eq_left (by omega)
  rw [hs, hj, hmin] at hv
  rw [hv]
  have hnat : (j + 2) * k + (2 * j + 3) = (k + 1) * (j + 2) + (j + 1) := by ring
  rw [hnat]
  push_cast <;> ring

/-- The family value is never of Kravitz's form `s/(ns+1)` (here `n = k + 1`, `j ≥ 1`). -/
theorem not_kravitz_form (k : ℕ) {j : ℕ} (hj : 1 ≤ j) (s : ℕ) :
    ((j : ℝ) + 2) / (((k : ℝ) + 1) * ((j : ℝ) + 2) + ((j : ℝ) + 1)) ≠
      (s : ℝ) / (((k : ℝ) + 1) * s + 1) := by
  intro h
  have hd1 : (0 : ℝ) < ((k : ℝ) + 1) * ((j : ℝ) + 2) + ((j : ℝ) + 1) := by positivity
  have hd2 : (0 : ℝ) < ((k : ℝ) + 1) * (s : ℝ) + 1 := by positivity
  rw [div_eq_div_iff hd1.ne' hd2.ne'] at h
  have key : (j : ℝ) + 2 = (s : ℝ) * ((j : ℝ) + 1) := by linear_combination h
  have key' : j + 2 = s * (j + 1) := by exact_mod_cast key
  rcases Nat.lt_or_ge s 2 with hs | hs
  · interval_cases s <;> omega
  · have hm : 2 * (j + 1) ≤ s * (j + 1) := Nat.mul_le_mul_right (j + 1) hs
    omega

/-- The family value lies strictly below `1/n`. -/
theorem family_lt_inv (k j : ℕ) :
    ((j : ℝ) + 2) / (((k : ℝ) + 1) * ((j : ℝ) + 2) + ((j : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  nlinarith

/-- **Kravitz's original conjecture (Conjecture 1.2 of arXiv 1912.06034) fails for every
`n = k + 1 ≡ 1 (mod 6)`, `n ≥ 7`.**  UNCONDITIONAL. -/
theorem kravitz_fails {k : ℕ} (hk0 : 0 < k) (h6 : 6 ∣ k) : ¬ KravitzConj k := by
  intro hK
  obtain ⟨j, hj1, -, hv⟩ := kravitz_family hk0 h6
  have hk6 : 6 ≤ k := Nat.le_of_dvd hk0 h6
  have hpos : ∀ i, 0 < vFam k k (j + 2) i := vFam_pos (by omega) (by omega)
  rcases hK (vFam k k (j + 2)) hpos with ⟨s, -, hs⟩ | hge
  · rw [hv] at hs
    exact not_kravitz_form k hj1 s hs
  · rw [hv] at hge
    have := family_lt_inv k j
    linarith

/-- The counterexample, with all the data: positive distinct speeds, value below `1/n`, not of
Kravitz's form, and the value formula. -/
theorem kravitz_counterexample {k : ℕ} (hk0 : 0 < k) (h6 : 6 ∣ k) :
    ∃ j : ℕ, 1 ≤ j ∧ betaFam (k + 1) k = 2 * j + 3 ∧
      (∀ i, 0 < vFam k k (j + 2) i) ∧ Function.Injective (vFam k k (j + 2)) ∧
      ML (vFam k k (j + 2)) = ((j : ℝ) + 2) / (((k : ℝ) + 1) * ((j : ℝ) + 2) + ((j : ℝ) + 1)) ∧
      ML (vFam k k (j + 2)) < 1 / ((k : ℝ) + 1) ∧
      ∀ s : ℕ, ML (vFam k k (j + 2)) ≠ (s : ℝ) / (((k : ℝ) + 1) * s + 1) := by
  obtain ⟨j, hj1, hj, hv⟩ := kravitz_family hk0 h6
  have hk6 : 6 ≤ k := Nat.le_of_dvd hk0 h6
  refine ⟨j, hj1, hj, vFam_pos (by omega) (by omega),
    vFam_injective (N := k + 1) rfl (by omega) (by omega) (by omega), hv, ?_, ?_⟩
  · rw [hv]; exact family_lt_inv k j
  · intro s; rw [hv]; exact not_kravitz_form k hj1 s

/-- The value in the form of the brief: with `p = betaFam (k+1) k` (the least prime not dividing
`n - 1 = k`), `ML = (p+1)/((p+1)(n-1) + 2p)`. -/
theorem kravitz_value_p {k : ℕ} (hk0 : 0 < k) (h6 : 6 ∣ k) :
    ML (vFam k k ((betaFam (k + 1) k + 1) / 2)) =
      ((betaFam (k + 1) k : ℝ) + 1) /
        (((betaFam (k + 1) k : ℝ) + 1) * (k : ℝ) + 2 * (betaFam (k + 1) k : ℝ)) := by
  obtain ⟨j, -, hj, hv⟩ := kravitz_family hk0 h6
  have hm : (betaFam (k + 1) k + 1) / 2 = j + 2 := by omega
  rw [hm, hv, hj]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Lowest terms: `gcd(j+2, (k+1)(j+2) + (j+1)) = 1`. -/
theorem kravitz_coprime (k j : ℕ) : Nat.Coprime (j + 2) ((k + 1) * (j + 2) + (j + 1)) := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_mul_right_add_right]
  have h : Nat.Coprime (j + 1 + 1) (j + 1) := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact h

/-- Fan-Sun excess `q - n b` of the family value `b/q = (j+2)/((k+1)(j+2) + (j+1))`: it is `j + 1`,
i.e. `(p-1)/2` with `p = 2j+3`, and it is `≥ 2`. -/
theorem kravitz_excess {k : ℕ} (hk0 : 0 < k) (h6 : 6 ∣ k) :
    ∃ j : ℕ, betaFam (k + 1) k = 2 * j + 3 ∧
      ((k + 1) * (j + 2) + (j + 1)) - (k + 1) * (j + 2) = (betaFam (k + 1) k - 1) / 2 ∧
      2 ≤ (betaFam (k + 1) k - 1) / 2 := by
  obtain ⟨j, hj1, hj, -⟩ := kravitz_family hk0 h6
  exact ⟨j, hj, by omega, by omega⟩

/-! ### The instances `n = 7` and `n = 13` (from the compiled `corA_c`, `inst_13_12_3`) -/

/-- `n = 7`: `V = {1,2,3,4,5,7,18}` (`vFam 6 6 3`) has `ML = 3/23` (Fan-Sun's example). -/
theorem value_7 : ML (vFam 6 6 3) = 3 / 23 := by
  have h := (corA_c (k := 6) (N := 7) (r := 6) rfl rfl (by norm_num) (by norm_num) (by norm_num)).1
  rw [h]
  norm_num

/-- `n = 13`: `V = [13] \ {12} ∪ {36}` has `ML = 3/41` (excess `41 - 13·3 = 2`). -/
theorem value_13 : ML (vFam 12 12 3) = 3 / 41 := inst_13_12_3.1

theorem kravitz_fails_7 : ¬ KravitzConj 6 := kravitz_fails (by norm_num) (by norm_num)

theorem kravitz_fails_13 : ¬ KravitzConj 12 := kravitz_fails (by norm_num) (by norm_num)

/-- The `n = 7` counterexample, explicitly. -/
theorem kravitz_fails_7_explicit :
    ML (vFam 6 6 3) = 3 / 23 ∧ (3 : ℝ) / 23 < 1 / 7 ∧
      ∀ s : ℕ, (3 : ℝ) / 23 ≠ (s : ℝ) / (7 * s + 1) := by
  refine ⟨value_7, by norm_num, fun s h => ?_⟩
  rw [div_eq_div_iff (by norm_num) (by positivity)] at h
  have h' : (3 : ℝ) = 2 * s := by linarith
  have h'' : 3 = 2 * s := by exact_mod_cast h'
  omega

end SpectrumLaws
end LRSpectrumFull
