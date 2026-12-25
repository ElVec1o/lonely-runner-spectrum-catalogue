import LRSpectrumFull.LonelyNPWindow
import LRSpectrumFull.Sext6.Gen5.CritExc

/-!
# RandomRunners.Count5Spec: the five-speed corner count `E₅(N)`, statement and checks

`E5 N = #{V ⊆ {1,…,N} : |V| = 5, ML(V) < 1/5}` (`¬ Lonely V (1/5)`).

**The 13-versus-12 question (internal report I, Theorem F, n = 5).**  `Gen5.found5` lists 17 lines.  Five
of them are family members: `(1,2,3,4,5) = famA 1`, and `(1,3,4,5,7)`, `(1,3,4,7,10)`, `(1,3,4,7,15)`,
`(1,3,4,7,20)` are `famB 1, famB 2, famB 3, famB 4` up to order (`found5_family_members` below,
checked by `decide`).  The remaining 12 are the sporadic lines, with maxima
`8, 9, 11, 18, 27, 7, 27, 15, 19, 9, 13, 13`.  The "13 sporadics" of the `ExcML` docstring are these 12
plus `(1,3,4,5,7) = famB 1`.  `Gen5.Exc5` is a disjunction, so the double listing is harmless for
`gen5_iff`; for COUNTING it matters, and so does the maximum of `famB 1`, which is `7`, not `5`.

**Correction to the internal report I identity.**  internal report I states `E₅(N) = 2 D(⌊N/5⌋) + ∑_{12 sporadics} ⌊N/max u⌋`
(`opusI5` below).  This is FALSE: at `N = 5` the only 5-subset is `{1,2,3,4,5}`, with `ML = 1/6 < 1/5`,
so `E5 5 = 1` (`E5_five`, proved), while `opusI5 5 = 2` (`opusI5_five`); `opusI_identity_false`.
The family `{g·(1,3,4,7,5s)}` contributes `⌊N/7⌋` at `s = 1` (maximum `7`) and `⌊N/(5s)⌋` for
`s ≥ 2`, so the corrected identity (`Count5Identity`, a definition of the STATEMENT only) is
`E₅(N) = D(⌊N/5⌋) + (⌊N/7⌋ + ∑_{s=2}^{⌊N/5⌋} ⌊⌊N/5⌋/s⌋) + ∑_{12 sporadics} ⌊N/max u⌋`,
i.e. `2 D(⌊N/5⌋) - ⌊N/5⌋ + ⌊N/7⌋ + ∑ ⌊N/max u⌋`.  It agrees with `E5 5 = 1` (`formula5_five`).
The asymptotic constant of internal report I changes by `1/7 - 1/5`: `C₅ = 0.40176 - 0.05714 = 0.34462` (hand
arithmetic, not checked in Lean).

**Not proved here** (see README_LEAN.md for the plan): `Count5Identity` itself.  It needs a bridge from
`Finset ℕ` of card 5 to `Fin 5 → ℤ` with `Adm5`, the equivalence `Lonely V (1/5) ↔ Gen5.Hyp.Lonely5`,
`Gen5.Cover.gen5_iff`, the translation of `Exc5` into dilates of the 14 primitive shapes, and a
Finset bijection with `{(g, u)}`; estimated 600-1000 lines, importing `Gen5.Cover` (435-module
closure).

**Status.** UNCONDITIONAL for what is proved (`E5_five`, `opusI_identity_false`, the family-member
facts, the arithmetic checks).  `Count5Identity` is a `def` (a `Prop`), not a theorem.
Source of truth: internal report I, Section 4, Theorem F (n = 5); `Gen5.found5`, `Gen5.Exc5`
in `Sext6/Gen5/CritExc.lean`.

**Expected axioms.** `propext`, `Classical.choice`, `Quot.sound`.
-/

open Finset

namespace RandomRunners

open LonelyNP

/-! ### The count and the two candidate formulas -/

open Classical in
/-- `E₅(N)`: the number of 5-subsets of `{1,…,N}` with maximal loneliness `< 1/5`. -/
noncomputable def E5 (N : ℕ) : ℕ :=
  (((Finset.Icc 1 N).powersetCard 5).filter (fun V => ¬ Lonely V (1 / 5))).card

/-- Dirichlet's divisor summatory function `D(x) = ∑_{k ≤ x} ⌊x/k⌋`. -/
def Dsum (x : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 x, x / k

/-- Maxima of the 12 sporadic primitive five-speed sets (the `found5` lines that are not family
members), in `found5` order. -/
def spor5Max : List ℕ := [8, 9, 11, 18, 27, 7, 27, 15, 19, 9, 13, 13]

/-- The internal report I formula `2 D(⌊N/5⌋) + ∑ ⌊N/max u⌋` (refuted below). -/
def opusI5 (N : ℕ) : ℕ := 2 * Dsum (N / 5) + (spor5Max.map (fun m => N / m)).sum

/-- The corrected formula: family A, family B (`s = 1` has maximum 7), sporadics. -/
def formula5 (N : ℕ) : ℕ :=
  Dsum (N / 5) + (N / 7 + ∑ s ∈ Finset.Icc 2 (N / 5), (N / 5) / s) +
    (spor5Max.map (fun m => N / m)).sum

/-- **The corrected identity, as a statement** (not proved here). -/
def Count5Identity : Prop := ∀ N : ℕ, E5 N = formula5 N

/-! ### Arithmetic checks -/

theorem opusI5_five : opusI5 5 = 2 := by decide +kernel

theorem formula5_five : formula5 5 = 1 := by decide +kernel

theorem formula5_seven : formula5 7 = 3 := by decide +kernel

/-! ### `E₅(5) = 1` -/

theorem not_lonely_12345 : ¬ Lonely ({1, 2, 3, 4, 5} : Finset ℕ) (1 / 5) := by
  intro h
  have e : ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) = 1 / 5 := by norm_num
  rw [← e] at h
  obtain ⟨v, hv, s, hs, hw⟩ :=
    (lonely_iff_verify {1, 2, 3, 4, 5} ⟨1, by decide⟩ (by decide) 1 5 (by norm_num) (by norm_num)).1 h
  have hchk : ∀ v ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ∀ s : ℕ, s < v →
      ∃ w ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ¬ verify 1 5 v s w := by
    decide +kernel
  obtain ⟨w, hw', hnot⟩ := hchk v hv s hs
  exact hnot (hw w hw')

theorem powersetCard_five : (Finset.Icc 1 5).powersetCard 5 = {{1, 2, 3, 4, 5}} := by
  decide +kernel

theorem E5_five : E5 5 = 1 := by
  unfold E5
  rw [powersetCard_five, Finset.filter_singleton, if_pos not_lonely_12345, Finset.card_singleton]

/-- **The internal report I identity is false** (it fails at `N = 5`). -/
theorem opusI_identity_false : ¬ ∀ N : ℕ, E5 N = opusI5 N := by
  intro h
  have h5 := h 5
  rw [E5_five, opusI5_five] at h5
  omega

/-! ### The 13-versus-12 question: the family members inside `found5` -/

theorem found5_has_12345 : (![1, 2, 3, 4, 5] : Fin 5 → ℤ) ∈ Gen5.found5 := by decide +kernel

theorem found5_has_13457 : (![1, 3, 4, 5, 7] : Fin 5 → ℤ) ∈ Gen5.found5 := by decide +kernel

theorem famA1_excAbs : Gen5.ExcAbs (Gen5.famA 1) ![1, 2, 3, 4, 5] :=
  ⟨1, le_rfl, Equiv.refl _, by decide +kernel⟩

/-- `(1,3,4,5,7)` is `famB 1 = (1,3,4,7,5)` reordered (the swap of positions 3 and 4). -/
theorem famB1_excAbs : Gen5.ExcAbs (Gen5.famB 1) ![1, 3, 4, 5, 7] :=
  ⟨1, le_rfl, Equiv.swap 3 4, by decide +kernel⟩

theorem famB2_excAbs : Gen5.ExcAbs (Gen5.famB 2) ![1, 3, 4, 7, 10] :=
  ⟨1, le_rfl, Equiv.refl _, by decide +kernel⟩

theorem famB3_excAbs : Gen5.ExcAbs (Gen5.famB 3) ![1, 3, 4, 7, 15] :=
  ⟨1, le_rfl, Equiv.refl _, by decide +kernel⟩

theorem famB4_excAbs : Gen5.ExcAbs (Gen5.famB 4) ![1, 3, 4, 7, 20] :=
  ⟨1, le_rfl, Equiv.refl _, by decide +kernel⟩

/-- The five family members listed in `found5` (so `found5` = 12 sporadic lines + 5 family lines). -/
theorem found5_family_members :
    Gen5.ExcAbs (Gen5.famA 1) ![1, 2, 3, 4, 5] ∧ Gen5.ExcAbs (Gen5.famB 1) ![1, 3, 4, 5, 7] ∧
      Gen5.ExcAbs (Gen5.famB 2) ![1, 3, 4, 7, 10] ∧ Gen5.ExcAbs (Gen5.famB 3) ![1, 3, 4, 7, 15] ∧
      Gen5.ExcAbs (Gen5.famB 4) ![1, 3, 4, 7, 20] :=
  ⟨famA1_excAbs, famB1_excAbs, famB2_excAbs, famB3_excAbs, famB4_excAbs⟩

theorem found5_length : Gen5.found5.length = 17 := by decide +kernel

end RandomRunners
