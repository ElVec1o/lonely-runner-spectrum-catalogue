import LRSpectrumFull.Sext6.Gen5.Plane
import LRSpectrumFull.Sext6.Gen5.Sym

/-!
# Gen5 lane B: the explicit exceptional set `Exc5` and the two critical planes at n = 5   (2026-12-10)

* `Exc5 v` — `|v|` is, up to a permutation and a positive integer factor, one of the 17 found lines of the certificate
  (`found5`, extracted by `laneB/found5.py`) or a member of the families `(1,2,3,4,5s)`, `(1,3,4,7,5s)`, `s ≥ 1`.
* `crit_core` — on a critical plane `v = (α W, β)` (coordinate 3 free), a non-lonely `v` with nonzero entries has
  `|α| = k`, `|β| = 5 k s` (`k, s ≥ 1`): this is `plane_lonely` with `N = 5`.
* `crit_exc_i` (`i = 0..7`) — the eight critical children of the certificate (all in the rep
  `H1 = (1,1,1,0,0)`, `H2 = (0,-2,-1,0,1)`): `W_i` as computed from `M b`, conclusion `Exc5 v`.
-/

namespace Gen5

open Flag

/-- `|v|` is a positive multiple of a permutation of `w` -/
def ExcAbs (w v : Fin 5 → ℤ) : Prop :=
  ∃ k : ℤ, 1 ≤ k ∧ ∃ σ : Equiv.Perm (Fin 5), ∀ i, |v i| = k * w (σ i)

def famA (s : ℤ) : Fin 5 → ℤ := ![1, 2, 3, 4, 5 * s]
def famB (s : ℤ) : Fin 5 → ℤ := ![1, 3, 4, 7, 5 * s]

/-- the 17 found lines of `gen5_cert.txt` (normalised: sorted absolute values, gcd 1) -/
def found5 : List (Fin 5 → ℤ) :=
  [![1, 2, 3, 4, 5],
   ![1, 2, 3, 5, 8],
   ![1, 3, 4, 5, 7],
   ![1, 3, 4, 5, 9],
   ![1, 3, 4, 5, 11],
   ![1, 3, 4, 5, 18],
   ![1, 3, 4, 5, 27],
   ![1, 3, 4, 7, 10],
   ![1, 3, 4, 7, 15],
   ![1, 3, 4, 7, 20],
   ![1, 4, 5, 6, 7],
   ![1, 4, 5, 6, 27],
   ![1, 7, 8, 9, 15],
   ![2, 3, 5, 8, 19],
   ![2, 5, 7, 8, 9],
   ![3, 5, 8, 9, 13],
   ![3, 5, 8, 11, 13]]

/-- **The explicit exceptional set at n = 5.** -/
def Exc5 (v : Fin 5 → ℤ) : Prop :=
  (∃ w ∈ found5, ExcAbs w v) ∨ ∃ s : ℤ, 1 ≤ s ∧ (ExcAbs (famA s) v ∨ ExcAbs (famB s) v)

theorem crit_core (W : Fin 5 → ℤ) (hdiv : ∀ j, j ≠ 3 → ¬ (5 : ℤ) ∣ W j) (α β : ℤ) (v : Fin 5 → ℤ)
    (hv : ∀ j, v j = if j = 3 then β else α * W j) (hz : ∀ i, v i ≠ 0)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ dZ ((v j : ℝ) * t)) :
    ∃ k s : ℤ, 1 ≤ k ∧ 1 ≤ s ∧ |α| = k ∧ |β| = 5 * k * s := by
  have hα : α ≠ 0 := by intro h; apply hz 0; rw [hv]; simp [h]
  have hβ : β ≠ 0 := by intro h; apply hz 3; rw [hv]; simp [h]
  set g : ℤ := (Int.gcd α β : ℤ) with hg
  have hgpos : 0 < g := by simp only [g]; exact_mod_cast Int.gcd_pos_of_ne_zero_left β hα
  obtain ⟨a', ha'⟩ : (g : ℤ) ∣ α := Int.gcd_dvd_left ..
  obtain ⟨b', hb'⟩ : (g : ℤ) ∣ β := Int.gcd_dvd_right ..
  have hcop : IsCoprime a' b' := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h := Int.gcd_div_gcd_div_gcd (Int.gcd_pos_of_ne_zero_left β hα)
    have e1 : α / g = a' := by rw [ha']; exact Int.mul_ediv_cancel_left _ hgpos.ne'
    have e2 : β / g = b' := by rw [hb']; exact Int.mul_ediv_cancel_left _ hgpos.ne'
    rw [← hg] at h
    rwa [e1, e2] at h
  have ha0 : a' ≠ 0 := by rintro rfl; simp at ha'; exact hα ha'
  have hb0 : b' ≠ 0 := by rintro rfl; simp at hb'; exact hβ hb'
  have key : |a'| = 1 ∧ (5 : ℤ) ∣ b' := by
    by_contra hne
    have hcop' : IsCoprime b' |a'| := by
      rcases abs_choice a' with h | h <;> rw [h]
      · exact hcop.symm
      · exact hcop.symm.neg_right
    obtain ⟨t, hta, htv⟩ := plane_lonely (m := 5) 5 b' |a'| (by norm_num) (by
      have := abs_pos.2 ha0; omega) hcop' hne (fun j => if j = 3 then 1 else |W j|) (by
        intro j
        by_cases hj : j = 3
        · simp [hj]
        · simp only [hj, if_false]; rw [dvd_abs]; exact hdiv j hj)
    apply hNL
    refine ⟨t / g, fun j => ?_⟩
    have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
    by_cases hj : j = 3
    · rw [hv, if_pos hj, hb']
      have e : ((g * b' : ℤ) : ℝ) * (t / g) = (b' : ℝ) * t := by push_cast; field_simp
      rw [e]; push_cast at hta; exact_mod_cast hta
    · rw [hv, if_neg hj, ha']
      have h2 := htv j
      simp only [hj, if_false] at h2
      have e : ((g * a' * W j : ℤ) : ℝ) * (t / g) = ((a' * W j : ℤ) : ℝ) * t := by push_cast; field_simp
      rw [e]
      rcases abs_choice (a' * W j) with h | h
      · rw [← abs_mul] at h2; rw [← h]; exact h2
      · rw [← abs_mul] at h2
        generalize a' * W j = x at h h2 ⊢
        have hx : (x : ℝ) = -((|x| : ℤ) : ℝ) := by
          have : x = -|x| := by linarith
          exact_mod_cast this
        rw [hx, neg_mul, dZ_neg]; exact h2
  obtain ⟨h1, ⟨s', hs'⟩⟩ := key
  have hs0 : s' ≠ 0 := by rintro rfl; simp at hs'; exact hb0 hs'
  refine ⟨g, |s'|, by omega, by have := abs_pos.2 hs0; omega, ?_, ?_⟩
  · rw [ha', abs_mul, h1, abs_of_pos hgpos, mul_one]
  · rw [hb', hs', abs_mul, abs_mul, abs_of_pos hgpos]; norm_num; ring

theorem crit_exc_of (W T : Fin 5 → ℤ) (σ : Equiv.Perm (Fin 5)) (hσ3 : σ 3 = 4)
    (hdiv : ∀ j, j ≠ 3 → ¬ (5 : ℤ) ∣ W j) (hT : ∀ j, j ≠ 3 → |W j| = T (σ j))
    (α β : ℤ) (v : Fin 5 → ℤ) (hv : ∀ j, v j = if j = 3 then β else α * W j) (hz : ∀ i, v i ≠ 0)
    (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ dZ ((v j : ℝ) * t)) :
    ∃ s : ℤ, 1 ≤ s ∧ ExcAbs (Function.update T 4 (5 * s)) v := by
  obtain ⟨k, s, hk, hs, hα, hβ⟩ := crit_core W hdiv α β v hv hz hNL
  refine ⟨s, hs, k, hk, σ, fun i => ?_⟩
  by_cases hi : i = 3
  · subst hi; rw [hv, if_pos rfl, hσ3, hβ]; simp; ring
  · have h4 : σ i ≠ 4 := by rw [← hσ3]; exact fun h => hi (σ.injective h)
    rw [hv, if_neg hi, Function.update_of_ne h4, ← hT i hi, abs_mul, hα]

def W0 : Fin 5 → ℤ := ![-3, 1, 2, 0, 4]

def sig0 : Equiv.Perm (Fin 5) where
  toFun := ![2, 0, 1, 4, 3]
  invFun := ![1, 2, 0, 4, 3]
  left_inv := by decide
  right_inv := by decide

theorem crit_exc_0 (α β : ℤ) (v : Fin 5 → ℤ) (hv : ∀ j, v j = if j = 3 then β else α * W0 j)
    (hz : ∀ i, v i ≠ 0) (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ dZ ((v j : ℝ) * t)) : Exc5 v := by
  obtain ⟨s, hs, h⟩ := crit_exc_of W0 ![1, 2, 3, 4, 0] sig0 (by decide) (by decide) (by decide) α β v hv hz hNL
  refine Or.inr ⟨s, hs, Or.inl ?_⟩
  have e : Function.update (![1, 2, 3, 4, 0] : Fin 5 → ℤ) 4 (5 * s) = famA s := by
    funext j; fin_cases j <;> simp [famA]
  rwa [e] at h

def W1 : Fin 5 → ℤ := ![3, 1, -4, 0, -2]

def sig1 : Equiv.Perm (Fin 5) where
  toFun := ![2, 0, 3, 4, 1]
  invFun := ![1, 4, 0, 2, 3]
  left_inv := by decide
  right_inv := by decide

theorem crit_exc_1 (α β : ℤ) (v : Fin 5 → ℤ) (hv : ∀ j, v j = if j = 3 then β else α * W1 j)
    (hz : ∀ i, v i ≠ 0) (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ dZ ((v j : ℝ) * t)) : Exc5 v := by
  obtain ⟨s, hs, h⟩ := crit_exc_of W1 ![1, 2, 3, 4, 0] sig1 (by decide) (by decide) (by decide) α β v hv hz hNL
  refine Or.inr ⟨s, hs, Or.inl ?_⟩
  have e : Function.update (![1, 2, 3, 4, 0] : Fin 5 → ℤ) 4 (5 * s) = famA s := by
    funext j; fin_cases j <;> simp [famA]
  rwa [e] at h

def W2 : Fin 5 → ℤ := ![-4, 3, 1, 0, 7]

def sig2 : Equiv.Perm (Fin 5) where
  toFun := ![2, 1, 0, 4, 3]
  invFun := ![2, 1, 0, 4, 3]
  left_inv := by decide
  right_inv := by decide

theorem crit_exc_2 (α β : ℤ) (v : Fin 5 → ℤ) (hv : ∀ j, v j = if j = 3 then β else α * W2 j)
    (hz : ∀ i, v i ≠ 0) (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ dZ ((v j : ℝ) * t)) : Exc5 v := by
  obtain ⟨s, hs, h⟩ := crit_exc_of W2 ![1, 3, 4, 7, 0] sig2 (by decide) (by decide) (by decide) α β v hv hz hNL
  refine Or.inr ⟨s, hs, Or.inr ?_⟩
  have e : Function.update (![1, 3, 4, 7, 0] : Fin 5 → ℤ) 4 (5 * s) = famB s := by
    funext j; fin_cases j <;> simp [famB]
  rwa [e] at h

def W3 : Fin 5 → ℤ := ![-1, 3, -2, 0, 4]

def sig3 : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 1, 4, 3]
  invFun := ![0, 2, 1, 4, 3]
  left_inv := by decide
  right_inv := by decide

theorem crit_exc_3 (α β : ℤ) (v : Fin 5 → ℤ) (hv : ∀ j, v j = if j = 3 then β else α * W3 j)
    (hz : ∀ i, v i ≠ 0) (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ dZ ((v j : ℝ) * t)) : Exc5 v := by
  obtain ⟨s, hs, h⟩ := crit_exc_of W3 ![1, 2, 3, 4, 0] sig3 (by decide) (by decide) (by decide) α β v hv hz hNL
  refine Or.inr ⟨s, hs, Or.inl ?_⟩
  have e : Function.update (![1, 2, 3, 4, 0] : Fin 5 → ℤ) 4 (5 * s) = famA s := by
    funext j; fin_cases j <;> simp [famA]
  rwa [e] at h

def W4 : Fin 5 → ℤ := ![-1, -3, 4, 0, -2]

def sig4 : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 3, 4, 1]
  invFun := ![0, 4, 1, 2, 3]
  left_inv := by decide
  right_inv := by decide

theorem crit_exc_4 (α β : ℤ) (v : Fin 5 → ℤ) (hv : ∀ j, v j = if j = 3 then β else α * W4 j)
    (hz : ∀ i, v i ≠ 0) (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ dZ ((v j : ℝ) * t)) : Exc5 v := by
  obtain ⟨s, hs, h⟩ := crit_exc_of W4 ![1, 2, 3, 4, 0] sig4 (by decide) (by decide) (by decide) α β v hv hz hNL
  refine Or.inr ⟨s, hs, Or.inl ?_⟩
  have e : Function.update (![1, 2, 3, 4, 0] : Fin 5 → ℤ) 4 (5 * s) = famA s := by
    funext j; fin_cases j <;> simp [famA]
  rwa [e] at h

def W5 : Fin 5 → ℤ := ![-4, -3, 7, 0, 1]

def sig5 : Equiv.Perm (Fin 5) where
  toFun := ![2, 1, 3, 4, 0]
  invFun := ![4, 1, 0, 2, 3]
  left_inv := by decide
  right_inv := by decide

theorem crit_exc_5 (α β : ℤ) (v : Fin 5 → ℤ) (hv : ∀ j, v j = if j = 3 then β else α * W5 j)
    (hz : ∀ i, v i ≠ 0) (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ dZ ((v j : ℝ) * t)) : Exc5 v := by
  obtain ⟨s, hs, h⟩ := crit_exc_of W5 ![1, 3, 4, 7, 0] sig5 (by decide) (by decide) (by decide) α β v hv hz hNL
  refine Or.inr ⟨s, hs, Or.inr ?_⟩
  have e : Function.update (![1, 3, 4, 7, 0] : Fin 5 → ℤ) 4 (5 * s) = famB s := by
    funext j; fin_cases j <;> simp [famB]
  rwa [e] at h

def W6 : Fin 5 → ℤ := ![-3, 4, -1, 0, 7]

def sig6 : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 0, 4, 3]
  invFun := ![2, 0, 1, 4, 3]
  left_inv := by decide
  right_inv := by decide

theorem crit_exc_6 (α β : ℤ) (v : Fin 5 → ℤ) (hv : ∀ j, v j = if j = 3 then β else α * W6 j)
    (hz : ∀ i, v i ≠ 0) (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ dZ ((v j : ℝ) * t)) : Exc5 v := by
  obtain ⟨s, hs, h⟩ := crit_exc_of W6 ![1, 3, 4, 7, 0] sig6 (by decide) (by decide) (by decide) α β v hv hz hNL
  refine Or.inr ⟨s, hs, Or.inr ?_⟩
  have e : Function.update (![1, 3, 4, 7, 0] : Fin 5 → ℤ) 4 (5 * s) = famB s := by
    funext j; fin_cases j <;> simp [famB]
  rwa [e] at h

def W7 : Fin 5 → ℤ := ![3, 4, -7, 0, 1]

def sig7 : Equiv.Perm (Fin 5) where
  toFun := ![1, 2, 3, 4, 0]
  invFun := ![4, 0, 1, 2, 3]
  left_inv := by decide
  right_inv := by decide

theorem crit_exc_7 (α β : ℤ) (v : Fin 5 → ℤ) (hv : ∀ j, v j = if j = 3 then β else α * W7 j)
    (hz : ∀ i, v i ≠ 0) (hNL : ¬ ∃ t : ℝ, ∀ j, (1 : ℝ) / 5 ≤ dZ ((v j : ℝ) * t)) : Exc5 v := by
  obtain ⟨s, hs, h⟩ := crit_exc_of W7 ![1, 3, 4, 7, 0] sig7 (by decide) (by decide) (by decide) α β v hv hz hNL
  refine Or.inr ⟨s, hs, Or.inr ?_⟩
  have e : Function.update (![1, 3, 4, 7, 0] : Fin 5 → ℤ) 4 (5 * s) = famB s := by
    funext j; fin_cases j <;> simp [famB]
  rwa [e] at h

end Gen5

#print axioms Gen5.crit_exc_0
#print axioms Gen5.crit_exc_1
#print axioms Gen5.crit_exc_2
#print axioms Gen5.crit_exc_3
#print axioms Gen5.crit_exc_4
#print axioms Gen5.crit_exc_5
#print axioms Gen5.crit_exc_6
#print axioms Gen5.crit_exc_7
