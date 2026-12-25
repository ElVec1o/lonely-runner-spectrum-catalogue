import LRSpectrumFull.RandomRunners.Count5Spec
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat

/-!
# SpectrumLaws.Count5: the corrected five-speed count `E₅(N)`, counting half UNCONDITIONAL

**Target.** internal report L's corrected identity (`RandomRunners.Count5Identity`, a `Prop` in
`RandomRunners/Count5Spec.lean`):
  `E₅(N) = D(⌊N/5⌋) + (⌊N/7⌋ + ∑_{s=2}^{⌊N/5⌋} ⌊⌊N/5⌋/s⌋) + ∑_{12 sporadics u} ⌊N / max u⌋`
(`= 2 D(⌊N/5⌋) - ⌊N/5⌋ + ⌊N/7⌋ + ∑ ⌊N/max u⌋`), where `E₅(N)` counts 5-subsets of `{1,…,N}` with
`ML < 1/5`.

**What is proved here.**
* UNCONDITIONAL, the counting half (`card_exc5`): the number of 5-subsets of `{1,…,N}` that are
  *exceptional* in the sense of `Exc5Set` (a positive dilate `g·u` of one of the 14 primitive shapes:
  `{1,2,3,4,5s}`, `{1,3,4,7,5s}` (`s ≥ 1`), and the 12 sporadic sets of `Gen5.found5`) is exactly
  `RandomRunners.formula5 N`.  The proof is a bijection with an explicit index set: dilates of
  primitive sets determine `(g, u)` (`dil_cancel`, via `gcd(g·u) = g·gcd(u)`), the 14 shapes are
  pairwise distinct, and each shape contributes a divisor-type sum.
* CONDITIONAL (`count5_of_classif`): `Classif5 → RandomRunners.Count5Identity`, where `Classif5` is
  the classification "a 5-set of positive integers has `ML < 1/5` iff it is `Exc5Set`", in the
  `LonelyNP.Lonely` / `Finset ℕ` language.

**What is NOT proved (and why).** `Classif5` itself.  It is the Finset form of the compiled
`Gen5.Cover.gen5_iff` (`Sext6/Gen5/Cover.lean:139`, vectors `Fin 5 → ℤ`, `Adm5`, `Lonely5`,
`Exc5`).  The missing bridge: (i) `Finset ℕ` of card 5 ↔ sorted vector with `Adm5`; (ii)
`LonelyNP.Lonely V (1/5)` ↔ `Gen5.Hyp.Lonely5` (`dist1 x = |x - round x|` against
`min (fract x) (1 - fract x)`); (iii) `Exc5 v` (up to permutation and a positive factor, a line of
`found5` or `famA s`/`famB s`) ↔ `Exc5Set` of the image set (the 5 family lines of `found5` are
absorbed by the families, `RandomRunners.found5_family_members`).  Estimated 300-500 further lines
and the 435-module import closure of `Gen5.Cover`; not written blind.

**Source of truth.** internal Lean notes L §1(e) and §5; `RandomRunners/Count5Spec.lean`
(definitions `E5`, `Dsum`, `spor5Max`, `formula5`, `Count5Identity`); `Sext6/Gen5/CritExc.lean`
(`found5`, `famA`, `famB`, `Exc5`).
**Expected axioms.** `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace LRSpectrumFull
namespace SpectrumLaws

open Finset

/-! ### Shapes and dilations -/

/-- The dilate `g · u`. -/
def dilS (g : ℕ) (u : Finset ℕ) : Finset ℕ := u.image (fun x => g * x)

/-- Family A shape `{1, 2, 3, 4, 5s}` (`Gen5.famA s`). -/
def famAS (s : ℕ) : Finset ℕ := {1, 2, 3, 4, 5 * s}

/-- Family B shape `{1, 3, 4, 7, 5s}` (`Gen5.famB s`); for `s = 1` its maximum is `7`. -/
def famBS (s : ℕ) : Finset ℕ := {1, 3, 4, 7, 5 * s}

/-- The 12 sporadic primitive shapes, in `Gen5.found5` order (`RandomRunners.spor5Max` order). -/
def sp : ℕ → Finset ℕ
  | 0 => {1, 2, 3, 5, 8}
  | 1 => {1, 3, 4, 5, 9}
  | 2 => {1, 3, 4, 5, 11}
  | 3 => {1, 3, 4, 5, 18}
  | 4 => {1, 3, 4, 5, 27}
  | 5 => {1, 4, 5, 6, 7}
  | 6 => {1, 4, 5, 6, 27}
  | 7 => {1, 7, 8, 9, 15}
  | 8 => {2, 3, 5, 8, 19}
  | 9 => {2, 5, 7, 8, 9}
  | 10 => {3, 5, 8, 9, 13}
  | 11 => {3, 5, 8, 11, 13}
  | _ => ∅

/-- Their maxima (`= RandomRunners.spor5Max`). -/
def mx : ℕ → ℕ
  | 0 => 8
  | 1 => 9
  | 2 => 11
  | 3 => 18
  | 4 => 27
  | 5 => 7
  | 6 => 27
  | 7 => 15
  | 8 => 19
  | 9 => 9
  | 10 => 13
  | 11 => 13
  | _ => 1

/-- **Exceptional 5-sets**: positive dilates of the 14 primitive shapes. -/
def Exc5Set (V : Finset ℕ) : Prop :=
  (∃ g s : ℕ, 1 ≤ g ∧ 1 ≤ s ∧ V = dilS g (famAS s)) ∨
  (∃ g s : ℕ, 1 ≤ g ∧ 1 ≤ s ∧ V = dilS g (famBS s)) ∨
  (∃ g i : ℕ, 1 ≤ g ∧ i < 12 ∧ V = dilS g (sp i))

/-- **The five-speed classification in Finset form** (hypothesis of `count5_of_classif`; the Finset
translation of `Gen5.Cover.gen5_iff`, not proved here). -/
def Classif5 : Prop :=
  ∀ V : Finset ℕ, V.card = 5 → (∀ v ∈ V, 0 < v) → (¬ LonelyNP.Lonely V (1 / 5) ↔ Exc5Set V)

/-! ### Finite facts about the 12 sporadic shapes (kernel `decide`) -/

theorem spor_facts : ∀ i, i < 12 →
    (sp i).card = 5 ∧ mx i ∈ sp i ∧ (∀ y ∈ sp i, 1 ≤ y ∧ y ≤ mx i) ∧
      (∃ a ∈ sp i, ∃ b ∈ sp i, Nat.gcd a b = 1) ∧ ¬ (2 ∈ sp i ∧ 4 ∈ sp i) ∧
      ¬ (1 ∈ sp i ∧ 3 ∈ sp i ∧ 4 ∈ sp i ∧ 7 ∈ sp i) := by
  decide +kernel

theorem sp_inj : ∀ i, i < 12 → ∀ j, j < 12 → sp i = sp j → i = j := by
  decide +kernel

/-! ### gcd of a dilate; cancellation -/

theorem gcd_dilS (g : ℕ) (u : Finset ℕ) : (dilS g u).gcd id = g * u.gcd id := by
  unfold dilS
  rw [Finset.gcd_image]
  have h : u.gcd (id ∘ fun x => g * x) = u.gcd (fun x => g * id x) := rfl
  rw [h, Finset.gcd_mul_left, normalize_eq]

theorem gcd_eq_one_of_one_mem {u : Finset ℕ} (h : 1 ∈ u) : u.gcd id = 1 :=
  Nat.dvd_one.1 (Finset.gcd_dvd h)

theorem gcd_eq_one_of_coprime {u : Finset ℕ} {a b : ℕ} (ha : a ∈ u) (hb : b ∈ u)
    (hab : Nat.gcd a b = 1) : u.gcd id = 1 := by
  have h1 : u.gcd id ∣ a := Finset.gcd_dvd ha
  have h2 : u.gcd id ∣ b := Finset.gcd_dvd hb
  have h3 := Nat.dvd_gcd h1 h2
  rw [hab] at h3
  exact Nat.dvd_one.1 h3

/-- Dilates of primitive sets determine the factor and the shape. -/
theorem dil_cancel {g g' : ℕ} {u u' : Finset ℕ} (hg : 1 ≤ g) (hu : u.gcd id = 1)
    (hu' : u'.gcd id = 1) (h : dilS g u = dilS g' u') : g = g' ∧ u = u' := by
  have e : g = g' := by
    have hc := congrArg (fun V => V.gcd id) h
    simp only [gcd_dilS, hu, hu', Nat.mul_one] at hc
    exact hc
  refine ⟨e, ?_⟩
  rw [← e] at h
  have hinj : Function.Injective (fun x : ℕ => g * x) := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left (by omega) hab
  exact Finset.image_injective hinj h

theorem mem_dilS (g : ℕ) (u : Finset ℕ) {y : ℕ} (hy : y ∈ u) : g * y ∈ dilS g u :=
  Finset.mem_image.2 ⟨y, hy, rfl⟩

theorem card_dilS {g : ℕ} (hg : 1 ≤ g) (u : Finset ℕ) : (dilS g u).card = u.card := by
  unfold dilS
  apply Finset.card_image_of_injective
  intro a b hab
  exact Nat.eq_of_mul_eq_mul_left (by omega) hab

theorem dilS_subset_Icc {g M N : ℕ} {u : Finset ℕ} (hg : 1 ≤ g) (hpos : ∀ y ∈ u, 1 ≤ y)
    (hmax : ∀ y ∈ u, y ≤ M) (hN : g * M ≤ N) : dilS g u ⊆ Icc 1 N := by
  intro x hx
  unfold dilS at hx
  rw [Finset.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [Finset.mem_Icc]
  exact ⟨Nat.mul_pos hg (hpos y hy), Nat.le_trans (Nat.mul_le_mul_left g (hmax y hy)) hN⟩

/-! ### The two families -/

theorem card_famAS {s : ℕ} (hs : 1 ≤ s) : (famAS s).card = 5 := by
  unfold famAS
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals (simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega)

theorem card_famBS {s : ℕ} (hs : 1 ≤ s) : (famBS s).card = 5 := by
  unfold famBS
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals (simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega)

theorem famAS_bounds {s : ℕ} (hs : 1 ≤ s) : ∀ y ∈ famAS s, 1 ≤ y ∧ y ≤ 5 * s := by
  intro y hy
  simp only [famAS, Finset.mem_insert, Finset.mem_singleton] at hy
  omega

theorem famBS_bounds {s : ℕ} (hs : 2 ≤ s) : ∀ y ∈ famBS s, 1 ≤ y ∧ y ≤ 5 * s := by
  intro y hy
  simp only [famBS, Finset.mem_insert, Finset.mem_singleton] at hy
  omega

theorem famBS1_bounds : ∀ y ∈ famBS 1, 1 ≤ y ∧ y ≤ 7 := by
  intro y hy
  simp only [famBS, Finset.mem_insert, Finset.mem_singleton] at hy
  omega

theorem gcd_famAS (s : ℕ) : (famAS s).gcd id = 1 :=
  gcd_eq_one_of_one_mem (by simp [famAS])

theorem gcd_famBS (s : ℕ) : (famBS s).gcd id = 1 :=
  gcd_eq_one_of_one_mem (by simp [famBS])

theorem gcd_sp {i : ℕ} (hi : i < 12) : (sp i).gcd id = 1 := by
  obtain ⟨a, ha, b, hb, hab⟩ := (spor_facts i hi).2.2.2.1
  exact gcd_eq_one_of_coprime ha hb hab

theorem famAS_inj {s s' : ℕ} (h : famAS s = famAS s') : s = s' := by
  have hm : 5 * s ∈ famAS s' := by rw [← h]; simp [famAS]
  simp only [famAS, Finset.mem_insert, Finset.mem_singleton] at hm
  omega

theorem famBS_inj {s s' : ℕ} (h : famBS s = famBS s') : s = s' := by
  have hm : 5 * s ∈ famBS s' := by rw [← h]; simp [famBS]
  simp only [famBS, Finset.mem_insert, Finset.mem_singleton] at hm
  omega

theorem famAS_ne_famBS (s s' : ℕ) : famAS s ≠ famBS s' := by
  intro h
  have hm : 2 ∈ famBS s' := by rw [← h]; simp [famAS]
  simp only [famBS, Finset.mem_insert, Finset.mem_singleton] at hm
  omega

theorem famAS_ne_sp (s : ℕ) {i : ℕ} (hi : i < 12) : famAS s ≠ sp i := by
  intro h
  apply (spor_facts i hi).2.2.2.2.1
  rw [← h]
  simp [famAS]

theorem famBS_ne_sp (s : ℕ) {i : ℕ} (hi : i < 12) : famBS s ≠ sp i := by
  intro h
  apply (spor_facts i hi).2.2.2.2.2
  rw [← h]
  simp [famBS]

/-! ### Index sets and their sizes -/

/-- `(s, g)` with `1 ≤ s ≤ ⌊N/5⌋`, `1 ≤ g ≤ ⌊⌊N/5⌋/s⌋` (family A). -/
def IA (N : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 1 (N / 5)).sigma (fun s => Icc 1 ((N / 5) / s))

/-- `(s, g)` with `2 ≤ s ≤ ⌊N/5⌋` (family B, `s ≥ 2`). -/
def IB2 (N : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 2 (N / 5)).sigma (fun s => Icc 1 ((N / 5) / s))

/-- `(i, g)` with `i < 12`, `1 ≤ g ≤ ⌊N / max u_i⌋` (sporadics). -/
def IS (N : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range 12).sigma (fun i => Icc 1 (N / mx i))

def TA (N : ℕ) : Finset (Finset ℕ) := (IA N).image (fun x => dilS x.2 (famAS x.1))
def TB1 (N : ℕ) : Finset (Finset ℕ) := (Icc 1 (N / 7)).image (fun g => dilS g (famBS 1))
def TB2 (N : ℕ) : Finset (Finset ℕ) := (IB2 N).image (fun x => dilS x.2 (famBS x.1))
def TS (N : ℕ) : Finset (Finset ℕ) := (IS N).image (fun x => dilS x.2 (sp x.1))

theorem card_IA (N : ℕ) : (IA N).card = RandomRunners.Dsum (N / 5) := by
  unfold IA RandomRunners.Dsum
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.card_Icc]
  simp

theorem card_IB2 (N : ℕ) : (IB2 N).card = ∑ s ∈ Icc 2 (N / 5), (N / 5) / s := by
  unfold IB2
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.card_Icc]
  simp

theorem card_IS (N : ℕ) : (IS N).card = (RandomRunners.spor5Max.map (fun m => N / m)).sum := by
  unfold IS
  rw [Finset.card_sigma]
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mx, RandomRunners.spor5Max, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem card_TA (N : ℕ) : (TA N).card = (IA N).card := by
  unfold TA
  apply Finset.card_image_of_injOn
  rintro ⟨s, g⟩ hx ⟨s', g'⟩ hy hxy
  rw [Finset.mem_coe] at hx hy
  simp only [IA, Finset.mem_sigma, Finset.mem_Icc] at hx hy
  have hxy' : dilS g (famAS s) = dilS g' (famAS s') := hxy
  obtain ⟨hg, hu⟩ := dil_cancel (by omega) (gcd_famAS s) (gcd_famAS s') hxy'
  have hs := famAS_inj hu
  subst hg
  subst hs
  rfl

theorem card_TB1 (N : ℕ) : (TB1 N).card = N / 7 := by
  unfold TB1
  rw [Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro g hg g' hg' hgg
    rw [Finset.mem_coe, Finset.mem_Icc] at hg hg'
    have hgg' : dilS g (famBS 1) = dilS g' (famBS 1) := hgg
    exact (dil_cancel (by omega) (gcd_famBS 1) (gcd_famBS 1) hgg').1

theorem card_TB2 (N : ℕ) : (TB2 N).card = (IB2 N).card := by
  unfold TB2
  apply Finset.card_image_of_injOn
  rintro ⟨s, g⟩ hx ⟨s', g'⟩ hy hxy
  rw [Finset.mem_coe] at hx hy
  simp only [IB2, Finset.mem_sigma, Finset.mem_Icc] at hx hy
  have hxy' : dilS g (famBS s) = dilS g' (famBS s') := hxy
  obtain ⟨hg, hu⟩ := dil_cancel (by omega) (gcd_famBS s) (gcd_famBS s') hxy'
  have hs := famBS_inj hu
  subst hg
  subst hs
  rfl

theorem card_TS (N : ℕ) : (TS N).card = (IS N).card := by
  unfold TS
  apply Finset.card_image_of_injOn
  rintro ⟨i, g⟩ hx ⟨i', g'⟩ hy hxy
  rw [Finset.mem_coe] at hx hy
  simp only [IS, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx hy
  have hxy' : dilS g (sp i) = dilS g' (sp i') := hxy
  obtain ⟨hg, hu⟩ := dil_cancel (by omega) (gcd_sp hx.1) (gcd_sp hy.1) hxy'
  have hi := sp_inj i hx.1 i' hy.1 hu
  subst hg
  subst hi
  rfl

/-! ### Disjointness of the four pieces -/

theorem memTA {N : ℕ} {V : Finset ℕ} (h : V ∈ TA N) :
    ∃ g s, 1 ≤ g ∧ 1 ≤ s ∧ V = dilS g (famAS s) := by
  unfold TA at h
  rw [Finset.mem_image] at h
  obtain ⟨⟨s, g⟩, hx, rfl⟩ := h
  simp only [IA, Finset.mem_sigma, Finset.mem_Icc] at hx
  exact ⟨g, s, hx.2.1, hx.1.1, rfl⟩

theorem memTB1 {N : ℕ} {V : Finset ℕ} (h : V ∈ TB1 N) : ∃ g, 1 ≤ g ∧ V = dilS g (famBS 1) := by
  unfold TB1 at h
  rw [Finset.mem_image] at h
  obtain ⟨g, hg, rfl⟩ := h
  rw [Finset.mem_Icc] at hg
  exact ⟨g, hg.1, rfl⟩

theorem memTB2 {N : ℕ} {V : Finset ℕ} (h : V ∈ TB2 N) :
    ∃ g s, 1 ≤ g ∧ 2 ≤ s ∧ V = dilS g (famBS s) := by
  unfold TB2 at h
  rw [Finset.mem_image] at h
  obtain ⟨⟨s, g⟩, hx, rfl⟩ := h
  simp only [IB2, Finset.mem_sigma, Finset.mem_Icc] at hx
  exact ⟨g, s, hx.2.1, hx.1.1, rfl⟩

theorem memTS {N : ℕ} {V : Finset ℕ} (h : V ∈ TS N) : ∃ g i, 1 ≤ g ∧ i < 12 ∧ V = dilS g (sp i) := by
  unfold TS at h
  rw [Finset.mem_image] at h
  obtain ⟨⟨i, g⟩, hx, rfl⟩ := h
  simp only [IS, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx
  exact ⟨g, i, hx.2.1, hx.1, rfl⟩

theorem disj_A_B1 (N : ℕ) : Disjoint (TA N) (TB1 N) := by
  rw [Finset.disjoint_left]
  intro V h1 h2
  obtain ⟨g, s, hg, -, rfl⟩ := memTA h1
  obtain ⟨g', hg', he⟩ := memTB1 h2
  exact famAS_ne_famBS s 1 (dil_cancel hg (gcd_famAS s) (gcd_famBS 1) he).2

theorem disj_A_B2 (N : ℕ) : Disjoint (TA N) (TB2 N) := by
  rw [Finset.disjoint_left]
  intro V h1 h2
  obtain ⟨g, s, hg, -, rfl⟩ := memTA h1
  obtain ⟨g', s', hg', -, he⟩ := memTB2 h2
  exact famAS_ne_famBS s s' (dil_cancel hg (gcd_famAS s) (gcd_famBS s') he).2

theorem disj_B1_B2 (N : ℕ) : Disjoint (TB1 N) (TB2 N) := by
  rw [Finset.disjoint_left]
  intro V h1 h2
  obtain ⟨g, hg, rfl⟩ := memTB1 h1
  obtain ⟨g', s', hg', hs', he⟩ := memTB2 h2
  have := famBS_inj (dil_cancel hg (gcd_famBS 1) (gcd_famBS s') he).2
  omega

theorem disj_A_S (N : ℕ) : Disjoint (TA N) (TS N) := by
  rw [Finset.disjoint_left]
  intro V h1 h2
  obtain ⟨g, s, hg, -, rfl⟩ := memTA h1
  obtain ⟨g', i, hg', hi, he⟩ := memTS h2
  exact famAS_ne_sp s hi (dil_cancel hg (gcd_famAS s) (gcd_sp hi) he).2

theorem disj_B1_S (N : ℕ) : Disjoint (TB1 N) (TS N) := by
  rw [Finset.disjoint_left]
  intro V h1 h2
  obtain ⟨g, hg, rfl⟩ := memTB1 h1
  obtain ⟨g', i, hg', hi, he⟩ := memTS h2
  exact famBS_ne_sp 1 hi (dil_cancel hg (gcd_famBS 1) (gcd_sp hi) he).2

theorem disj_B2_S (N : ℕ) : Disjoint (TB2 N) (TS N) := by
  rw [Finset.disjoint_left]
  intro V h1 h2
  obtain ⟨g, s, hg, -, rfl⟩ := memTB2 h1
  obtain ⟨g', i, hg', hi, he⟩ := memTS h2
  exact famBS_ne_sp s hi (dil_cancel hg (gcd_famBS s) (gcd_sp hi) he).2

/-! ### The exceptional 5-subsets of `{1,…,N}` are exactly the four pieces -/

/-- From `g · m ≤ N`, `g ≥ 1`, `m = 5 s` to the index bounds of `IA`/`IB2`. -/
theorem idx_bounds {g s N : ℕ} (hg : 1 ≤ g) (hs : 1 ≤ s) (h : g * (5 * s) ≤ N) :
    s ≤ N / 5 ∧ g ≤ N / 5 / s := by
  have h5 : g * s * 5 ≤ N := by
    have e : g * (5 * s) = g * s * 5 := by rw [Nat.mul_comm 5 s, Nat.mul_assoc]
    rw [← e]
    exact h
  have h6 : g * s ≤ N / 5 := (Nat.le_div_iff_mul_le (by omega)).2 h5
  have h7 : g ≤ N / 5 / s := (Nat.le_div_iff_mul_le (by omega)).2 h6
  have h8 : s ≤ g * s := Nat.le_mul_of_pos_left s (by omega)
  exact ⟨by omega, h7⟩

/-- Converse of `idx_bounds`. -/
theorem idx_bounds_inv {g s N : ℕ} (hs : 1 ≤ s) (h : g ≤ N / 5 / s) : g * (5 * s) ≤ N := by
  have h6 : g * s ≤ N / 5 := (Nat.le_div_iff_mul_le (by omega)).1 h
  have h5 : g * s * 5 ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 h6
  have e : g * (5 * s) = g * s * 5 := by rw [Nat.mul_comm 5 s, Nat.mul_assoc]
  rw [e]
  exact h5

open Classical in
theorem filter_eq_pieces (N : ℕ) :
    ((Icc 1 N).powersetCard 5).filter Exc5Set = TA N ∪ TB1 N ∪ TB2 N ∪ TS N := by
  ext V
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union]
  constructor
  · rintro ⟨⟨hsub, -⟩, hexc⟩
    rcases hexc with ⟨g, s, hg, hs, rfl⟩ | ⟨g, s, hg, hs, rfl⟩ | ⟨g, i, hg, hi, rfl⟩
    · -- family A
      left; left; left
      have hm := hsub (mem_dilS g (famAS s) (y := 5 * s) (by simp [famAS]))
      rw [Finset.mem_Icc] at hm
      obtain ⟨b1, b2⟩ := idx_bounds hg hs hm.2
      unfold TA
      rw [Finset.mem_image]
      refine ⟨⟨s, g⟩, ?_, rfl⟩
      simp only [IA, Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hs, b1⟩, ⟨hg, b2⟩⟩
    · -- family B
      rcases Nat.lt_or_ge s 2 with hs2 | hs2
      · -- `s = 1`
        have hs1 : s = 1 := by omega
        subst hs1
        left; left; right
        have hm := hsub (mem_dilS g (famBS 1) (y := 7) (by simp [famBS]))
        rw [Finset.mem_Icc] at hm
        unfold TB1
        rw [Finset.mem_image]
        refine ⟨g, ?_, rfl⟩
        rw [Finset.mem_Icc]
        exact ⟨hg, (Nat.le_div_iff_mul_le (by omega)).2 hm.2⟩
      · left; right
        have hm := hsub (mem_dilS g (famBS s) (y := 5 * s) (by simp [famBS]))
        rw [Finset.mem_Icc] at hm
        obtain ⟨b1, b2⟩ := idx_bounds hg hs hm.2
        unfold TB2
        rw [Finset.mem_image]
        refine ⟨⟨s, g⟩, ?_, rfl⟩
        simp only [IB2, Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨hs2, b1⟩, ⟨hg, b2⟩⟩
    · -- sporadic
      right
      have hm := hsub (mem_dilS g (sp i) (spor_facts i hi).2.1)
      rw [Finset.mem_Icc] at hm
      unfold TS
      rw [Finset.mem_image]
      refine ⟨⟨i, g⟩, ?_, rfl⟩
      simp only [IS, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      have hmx : 0 < mx i := by
        have := ((spor_facts i hi).2.2.1 (mx i) (spor_facts i hi).2.1).1
        omega
      exact ⟨hi, hg, (Nat.le_div_iff_mul_le hmx).2 hm.2⟩
  · rintro (((h | h) | h) | h)
    · unfold TA at h
      obtain ⟨⟨s, g⟩, hx, rfl⟩ := Finset.mem_image.1 h
      simp only [IA, Finset.mem_sigma, Finset.mem_Icc] at hx
      obtain ⟨⟨hs1, -⟩, hg1, hg2⟩ := hx
      refine ⟨⟨?_, ?_⟩, Or.inl ⟨g, s, hg1, hs1, rfl⟩⟩
      · exact dilS_subset_Icc hg1 (fun y hy => (famAS_bounds hs1 y hy).1)
          (fun y hy => (famAS_bounds hs1 y hy).2) (idx_bounds_inv hs1 hg2)
      · rw [card_dilS hg1, card_famAS hs1]
    · unfold TB1 at h
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.mem_Icc] at hg
      refine ⟨⟨?_, ?_⟩, Or.inr (Or.inl ⟨g, 1, hg.1, le_rfl, rfl⟩)⟩
      · refine dilS_subset_Icc hg.1 (fun y hy => (famBS1_bounds y hy).1)
          (fun y hy => (famBS1_bounds y hy).2) ?_
        exact (Nat.le_div_iff_mul_le (by omega)).1 hg.2
      · rw [card_dilS hg.1, card_famBS le_rfl]
    · unfold TB2 at h
      obtain ⟨⟨s, g⟩, hx, rfl⟩ := Finset.mem_image.1 h
      simp only [IB2, Finset.mem_sigma, Finset.mem_Icc] at hx
      obtain ⟨⟨hs2, hsN⟩, hg1, hg2⟩ := hx
      refine ⟨⟨?_, ?_⟩, Or.inr (Or.inl ⟨g, s, hg1, by omega, rfl⟩)⟩
      · exact dilS_subset_Icc hg1 (fun y hy => (famBS_bounds hs2 y hy).1)
          (fun y hy => (famBS_bounds hs2 y hy).2) (idx_bounds_inv (by omega) hg2)
      · rw [card_dilS hg1, card_famBS (s := s) (by omega)]
    · unfold TS at h
      obtain ⟨⟨i, g⟩, hx, rfl⟩ := Finset.mem_image.1 h
      simp only [IS, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx
      obtain ⟨hi, hg1, hg2⟩ := hx
      have hF := spor_facts i hi
      have hmx : 0 < mx i := by
        have := (hF.2.2.1 (mx i) hF.2.1).1
        omega
      refine ⟨⟨?_, ?_⟩, Or.inr (Or.inr ⟨g, i, hg1, hi, rfl⟩)⟩
      · exact dilS_subset_Icc hg1 (fun y hy => (hF.2.2.1 y hy).1) (fun y hy => (hF.2.2.1 y hy).2)
          ((Nat.le_div_iff_mul_le hmx).1 hg2)
      · rw [card_dilS hg1, hF.1]

/-! ### The count -/

open Classical in
/-- **Counting half of the corrected `E₅` identity (UNCONDITIONAL).**  The number of exceptional
5-subsets of `{1,…,N}` is `formula5 N`. -/
theorem card_exc5 (N : ℕ) :
    (((Icc 1 N).powersetCard 5).filter Exc5Set).card = RandomRunners.formula5 N := by
  rw [filter_eq_pieces N]
  have d1 : Disjoint (TA N ∪ TB1 N ∪ TB2 N) (TS N) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨disj_A_S N, disj_B1_S N⟩, disj_B2_S N⟩
  have d2 : Disjoint (TA N ∪ TB1 N) (TB2 N) := by
    rw [Finset.disjoint_union_left]
    exact ⟨disj_A_B2 N, disj_B1_B2 N⟩
  rw [Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2,
    Finset.card_union_of_disjoint (disj_A_B1 N)]
  rw [card_TA, card_TB1, card_TB2, card_TS, card_IA, card_IB2, card_IS]
  unfold RandomRunners.formula5
  omega

open Classical in
/-- **The corrected identity, CONDITIONAL on the Finset classification `Classif5`.** -/
theorem count5_of_classif (h : Classif5) : RandomRunners.Count5Identity := by
  intro N
  unfold RandomRunners.E5
  rw [← card_exc5 N]
  congr 1
  apply Finset.filter_congr
  intro V hV
  rw [Finset.mem_powersetCard] at hV
  have hpos : ∀ v ∈ V, 0 < v := by
    intro v hv
    have := Finset.mem_Icc.1 (hV.1 hv)
    omega
  exact h V hV.2 hpos

end SpectrumLaws
end LRSpectrumFull
