import LRSpectrumFull.Sext6.Gen5.Link
import LRSpectrumFull.Sext6.Gen5.Sound

/-!
# Gen5: the R+ clause of `keepI` holds for the depth-3 class of every flag through a certified rep (2026-12-10)

Pieces: `proj_ne_zero` (flag vectors are not in the span of the earlier ones), `rows_span` (the three rows of a
rep span `(L₂)ᗮ`, by a dimension count from `det Γ > 0`), list ↔ matrix conversions, and `rplus_rep`.
-/

namespace Gen5.Flag

open RealInnerProductSpace Matrix

variable {n : ℕ}

theorem mem_Lsp_of_lt (hs : ℕ → Fin n → ℤ) {j k : ℕ} (h : j < k) : emb (hs j) ∈ Lsp hs k :=
  Submodule.subset_span (by simp only [Finset.coe_image, Finset.coe_range]; exact ⟨j, h, rfl⟩)

/-- `Lsp hs k` is the span of the family `hs ∘ (· : Fin k)`. -/
theorem Lsp_eq (hs : ℕ → Fin n → ℤ) (k : ℕ) :
    Lsp hs k = Submodule.span ℝ (Set.range fun j : Fin k => emb (hs j)) := by
  simp only [Lsp, Finset.coe_image, Finset.coe_range]
  congr 1
  ext x; constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, j.2, rfl⟩

/-- A flag vector is not in the span of the earlier ones. -/
theorem proj_ne_zero (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (k : ℕ) (hk : k < n - 1) :
    proj hs k (emb (hs k)) ≠ 0 := by
  intro h0
  have hmem : emb (hs k) ∈ Lsp hs k := by
    have := sub_proj_mem hs k (emb (hs k)); rwa [h0, sub_zero] at this
  have hli := hF.indep
  have hns := hli.notMem_span_image (s := {j : Fin (n - 1) | (j : ℕ) < k}) (x := ⟨k, hk⟩) (by simp)
  apply hns
  have : Lsp hs k ≤ Submodule.span ℝ ((fun i : Fin (n - 1) => emb (hs i)) '' {j | (j : ℕ) < k}) := by
    rw [Lsp, Submodule.span_le]
    intro x hx
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact Submodule.subset_span ⟨⟨j, by omega⟩, hj, rfl⟩
  exact this hmem

/-- Rows with an invertible Gram matrix are linearly independent. -/
theorem rows_indep {d : ℕ} (B : Matrix (Fin d) (Fin n) ℝ) (hG : IsUnit (B * Bᵀ).det) :
    LinearIndependent ℝ (fun i => tl (B i)) := by
  rw [Fintype.linearIndependent_iff]
  intro l hl
  have h1 : Bᵀ *ᵥ l = 0 := by
    have := tl_mulVec_transpose B l
    rw [hl] at this
    have h := congrArg (WithLp.ofLp) this
    simpa [tl] using h
  have h2 : (B * Bᵀ) *ᵥ l = 0 := by rw [← mulVec_mulVec, h1, mulVec_zero]
  have h3 : l = (B * Bᵀ)⁻¹ *ᵥ ((B * Bᵀ) *ᵥ l) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]
  intro i
  rw [h3, h2, mulVec_zero]; rfl

/-- **Dimension count.** `n - (k+1)` independent rows orthogonal to `h₁ … h_{k+1}` span `(L_{k+1})ᗮ`. -/
theorem rows_span (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (k : ℕ) (hk : k + 1 ≤ n - 1)
    {d : ℕ} (hd : d + (k + 1) = n) (B : Matrix (Fin d) (Fin n) ℝ) (hG : IsUnit (B * Bᵀ).det)
    (horth : ∀ i, ∀ j, j < k + 1 → ⟪tl (B i), emb (hs j)⟫ = 0) :
    Submodule.span ℝ (Set.range fun i => tl (B i)) = (Lsp hs (k + 1))ᗮ := by
  have hle : Submodule.span ℝ (Set.range fun i => tl (B i)) ≤ (Lsp hs (k + 1))ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal']
    intro u hu
    rw [Lsp_eq] at hu
    refine Submodule.span_induction (p := fun u _ => ⟪tl (B i), u⟫ = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨j, rfl⟩; exact horth i j j.2
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro a x _ hx; rw [inner_smul_right, hx, mul_zero]
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => tl (B i))) = d := by
    rw [finrank_span_eq_card (rows_indep B hG)]; simp
  have hLi : LinearIndependent ℝ (fun j : Fin (k + 1) => emb (hs j)) := by
    have := hF.indep.comp (fun j : Fin (k + 1) => (⟨j, by omega⟩ : Fin (n - 1)))
      (fun a b h => by simp [Fin.ext_iff] at h; exact Fin.ext h)
    exact this
  have h2 : Module.finrank ℝ (Lsp hs (k + 1)) = k + 1 := by
    rw [Lsp_eq, finrank_span_eq_card hLi]; simp
  have h3 := Submodule.finrank_add_finrank_orthogonal (Lsp hs (k + 1))
  rw [h2, finrank_euclideanSpace, Fintype.card_fin] at h3
  rw [h1]; omega

end Gen5.Flag

namespace Gen5

open Matrix

theorem dot_eq_range : ∀ (l1 l2 : List Int),
    dot l1 l2 = ∑ j ∈ Finset.range l2.length, l1.getD j 0 * l2.getD j 0
  | [], l2 => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | a :: as, b :: bs => by
    rw [dot, dot_eq_range as bs, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem dot_comm' (l1 l2 : List Int) (h1 : l1.length = l2.length) : dot l1 l2 = dot l2 l1 := by
  rw [dot_eq_range, dot_eq_range, h1]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem dot_comm : ∀ (l1 l2 : List Int), dot l1 l2 = dot l2 l1
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by rw [dot, dot, dot_comm as bs, mul_comm]

def V5 (l : List Int) : Fin 5 → ℤ := fun j => l.getD j 0

theorem dot_V5 (l1 l2 : List Int) (h2 : l2.length = 5) : dot l1 l2 = V5 l1 ⬝ᵥ V5 l2 := by
  rw [dot_eq_range, h2, dotProduct, ← Fin.sum_univ_eq_sum_range (fun j => l1.getD j 0 * l2.getD j 0)]
  rfl

def M3 (b : List (List Int)) : Matrix (Fin 3) (Fin 5) ℤ := fun i j => (b.getD i []).getD j 0

theorem det4_expand (a b c d e f g h i j k l m n' o p : Int) :
    det4 [a, b, c, d, e, f, g, h, i, j, k, l, m, n', o, p] =
      a * det3 [f, g, h, j, k, l, n', o, p] - b * det3 [e, g, h, i, k, l, m, o, p] +
        c * det3 [e, f, h, i, j, l, m, n', p] - d * det3 [e, f, g, i, j, k, m, n', o] := by
  rfl

/-- bordered 4×4 determinant, polynomial identity -/
theorem det4_bordered (g00 g01 g02 g11 g12 g22 b0 b1 b2 s : Int) :
    det4 [g00, g01, g02, b0, g01, g11, g12, b1, g02, g12, g22, b2, b0, b1, b2, s] =
      det3 [g00, g01, g02, g01, g11, g12, g02, g12, g22] * s -
        (b0 * ((adj3 [g00, g01, g02, g01, g11, g12, g02, g12, g22]).getD 0 0 * b0 +
               (adj3 [g00, g01, g02, g01, g11, g12, g02, g12, g22]).getD 1 0 * b1 +
               (adj3 [g00, g01, g02, g01, g11, g12, g02, g12, g22]).getD 2 0 * b2) +
         b1 * ((adj3 [g00, g01, g02, g01, g11, g12, g02, g12, g22]).getD 3 0 * b0 +
               (adj3 [g00, g01, g02, g01, g11, g12, g02, g12, g22]).getD 4 0 * b1 +
               (adj3 [g00, g01, g02, g01, g11, g12, g02, g12, g22]).getD 5 0 * b2) +
         b2 * ((adj3 [g00, g01, g02, g01, g11, g12, g02, g12, g22]).getD 6 0 * b0 +
               (adj3 [g00, g01, g02, g01, g11, g12, g02, g12, g22]).getD 7 0 * b1 +
               (adj3 [g00, g01, g02, g01, g11, g12, g02, g12, g22]).getD 8 0 * b2)) := by
  rw [det4_expand]
  simp only [det3, adj3, List.getD_cons_zero, List.getD_cons_succ]
  ring

end Gen5

namespace Gen5

open Matrix RealInnerProductSpace

/-- **R+ for flags through a certified rep (n = 5).** If `repDataOK R` and the flag starts with `R.h1, R.h2`,
the depth-3 class `c = b h₃` satisfies the R+ clause of `keepI`. -/
theorem rplus_rep (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) :
    R.D * R.D ≤ adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) * R.Dm +
      dist ((M3 R.b *ᵥ hs 2) 0 * R.ab.getD 0 0 + (M3 R.b *ᵥ hs 2) 1 * R.ab.getD 1 0 +
        (M3 R.b *ᵥ hs 2) 2 * R.ab.getD 2 0) R.D *
      dist ((M3 R.b *ᵥ hs 2) 0 * R.ab.getD 0 0 + (M3 R.b *ᵥ hs 2) 1 * R.ab.getD 1 0 +
        (M3 R.b *ᵥ hs 2) 2 * R.ab.getD 2 0) R.D := by
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR
  have lh1 : R.h1.length = 5 := by tauto
  have lh2 : R.h2.length = 5 := by tauto
  have lb : R.b.length = 3 := by tauto
  have lrow : ∀ x ∈ R.b, x.length = 5 := hR.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hort : ∀ x ∈ R.b, dot x R.h1 = 0 ∧ dot x R.h2 = 0 := hR.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have eh1 : dot R.e R.h1 = 0 := by tauto
  have he5 : R.e.length = 5 := by tauto
  have eh2 : dot R.e R.h2 = 1 := by tauto
  have hg : R.g = flat (gram R.b) := by tauto
  have hadj : R.adj = adj3 R.g := by tauto
  have hDdef : R.D = det3 R.g := by tauto
  have hD : 0 < R.D := by tauto
  have hDmdef : R.Dm = det4 (flat (gram (R.b ++ [R.e]))) := by tauto
  have hDm : 0 < R.Dm := by tauto
  have hab : R.ab = matVec (rows3 R.adj) (matVec R.b R.e) := by tauto
  obtain ⟨r0, r1, r2, hb⟩ := List.length_eq_three.1 lb
  have l0 : r0.length = 5 := lrow r0 (by simp [hb])
  have l1 : r1.length = 5 := lrow r1 (by simp [hb])
  have l2 : r2.length = 5 := lrow r2 (by simp [hb])
  have o0 := hort r0 (by simp [hb])
  have o1 := hort r1 (by simp [hb])
  have o2 := hort r2 (by simp [hb])
  set Bz := M3 R.b with hBz
  have hrow : ∀ i : Fin 3, (fun j => Bz i j) = V5 (R.b.getD i []) := fun i => rfl
  -- Gram entries
  have hGe : ∀ i j : Fin 3, (Bz * Bzᵀ) i j = dot (R.b.getD i []) (R.b.getD j []) := by
    intro i j
    have lj : (R.b.getD j []).length = 5 := by
      fin_cases j <;> simp [hb, l0, l1, l2]
    rw [dot_V5 _ _ lj, mul_apply]; rfl
  have c10 : dot r1 r0 = dot r0 r1 := dot_comm _ _
  have c20 : dot r2 r0 = dot r0 r2 := dot_comm _ _
  have c21 : dot r2 r1 = dot r1 r2 := dot_comm _ _
  have hG3 : Bz * Bzᵀ = !![dot r0 r0, dot r0 r1, dot r0 r2; dot r0 r1, dot r1 r1, dot r1 r2;
      dot r0 r2, dot r1 r2, dot r2 r2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hGe, hb, c10, c20, c21]
  have hgl : R.g = [dot r0 r0, dot r0 r1, dot r0 r2, dot r0 r1, dot r1 r1, dot r1 r2,
      dot r0 r2, dot r1 r2, dot r2 r2] := by
    rw [hg, hb]; simp [gram, flat, c10, c20, c21]
  have eD : (Bz * Bzᵀ).det = R.D := by
    rw [hG3, det_fin_three, hDdef, hgl]; simp [det3]; ring
  have hβ : Bz *ᵥ V5 R.e = ![dot r0 R.e, dot r1 R.e, dot r2 R.e] := by
    ext i; fin_cases i <;> simp [mulVec, ← dot_V5 _ _ he5, hrow, hb] <;> rfl
  -- the flag hypotheses of `rplus_link_int`
  have hGu : IsUnit ((Bz.map (Int.cast : ℤ → ℝ)) * (Bz.map (Int.cast : ℤ → ℝ))ᵀ).det := by
    have : (Bz.map (Int.cast : ℤ → ℝ)) * (Bz.map (Int.cast : ℤ → ℝ))ᵀ = (Bz * Bzᵀ).map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [mul_apply, transpose_apply]
    rw [this, show ((Bz * Bzᵀ).map (Int.cast : ℤ → ℝ)) = (Int.castRingHom ℝ).mapMatrix (Bz * Bzᵀ) from rfl,
      ← RingHom.map_det, eD]
    exact isUnit_iff_ne_zero.2 (by simp; exact hD.ne')
  have hspan := Flag.rows_span v hs hF 1 (by norm_num) (d := 3) (by norm_num) _ hGu (by
    intro i j hj
    rw [Flag.emb_eq, Flag.inner_tl]
    have hji : j = 0 ∨ j = 1 := by omega
    have hrowi : (fun k => ((Bz.map (Int.cast : ℤ → ℝ)) i k)) = fun k => ((V5 (R.b.getD i []) k : ℤ) : ℝ) := rfl
    have hli : (R.b.getD i []) ∈ R.b := by
      fin_cases i <;> simp [hb]
    rcases hji with rfl | rfl
    · rw [h0]
      have := (hort _ hli).1
      rw [dot_V5 _ _ lh1] at this
      simp only [dotProduct, map_apply] at this ⊢
      exact_mod_cast this
    · rw [h1]
      have := (hort _ hli).2
      rw [dot_V5 _ _ lh2] at this
      simp only [dotProduct, map_apply] at this ⊢
      exact_mod_cast this)
  have E1 : (Bz * Bzᵀ).adjugate = !![dot r1 r1 * dot r2 r2 - dot r1 r2 * dot r1 r2,
      -(dot r0 r1 * dot r2 r2 - dot r0 r2 * dot r1 r2), dot r0 r1 * dot r1 r2 - dot r0 r2 * dot r1 r1;
      -(dot r0 r1 * dot r2 r2 - dot r1 r2 * dot r0 r2), dot r0 r0 * dot r2 r2 - dot r0 r2 * dot r0 r2,
      -(dot r0 r0 * dot r1 r2 - dot r0 r2 * dot r0 r1);
      dot r0 r1 * dot r1 r2 - dot r1 r1 * dot r0 r2, -(dot r0 r0 * dot r1 r2 - dot r0 r1 * dot r0 r2),
      dot r0 r0 * dot r1 r1 - dot r0 r1 * dot r0 r1] := by
    rw [hG3, adjugate_fin_three]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have ce0 : dot R.e r0 = dot r0 R.e := dot_comm _ _
  have ce1 : dot R.e r1 = dot r1 R.e := dot_comm _ _
  have ce2 : dot R.e r2 = dot r2 R.e := dot_comm _ _
  have e4 : R.Dm = det4 [dot r0 r0, dot r0 r1, dot r0 r2, dot r0 R.e, dot r0 r1, dot r1 r1, dot r1 r2, dot r1 R.e,
      dot r0 r2, dot r1 r2, dot r2 r2, dot r2 R.e, dot r0 R.e, dot r1 R.e, dot r2 R.e, dot R.e R.e] := by
    rw [hDmdef, hb]; simp [gram, flat, c10, c20, c21, ce0, ce1, ce2]
  have eDm : (Bz * Bzᵀ).det * (V5 R.e ⬝ᵥ V5 R.e) -
      (Bz *ᵥ V5 R.e) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ V5 R.e)) = R.Dm := by
    rw [e4, det4_bordered, ← dot_V5 _ _ he5, E1, hβ, eD, hDdef, hgl]
    simp [adj3, det3, dotProduct, mulVec, Fin.sum_univ_three]; try ring
  have eN : (Bz *ᵥ hs 2) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ hs 2)) =
      adjN R ((Bz *ᵥ hs 2) 0) ((Bz *ᵥ hs 2) 1) ((Bz *ᵥ hs 2) 2) := by
    rw [E1]; simp [adjN, hadj, hgl, adj3, dotProduct, mulVec, Fin.sum_univ_three]; ring
  have eA : (Bz *ᵥ hs 2) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ V5 R.e)) =
      (Bz *ᵥ hs 2) 0 * R.ab.getD 0 0 + (Bz *ᵥ hs 2) 1 * R.ab.getD 1 0 + (Bz *ᵥ hs 2) 2 * R.ab.getD 2 0 := by
    rw [E1, hβ, hab, hadj, hgl, hb]
    simp [adj3, matVec, rows3, dotProduct, mulVec, Fin.sum_univ_three, dot]; ring
  have key := Flag.rplus_link_int v hs hF 1 (by norm_num) Bz hspan (by rw [eD]; exact hD) (V5 R.e)
    (by
      intro j hj
      have : j = 0 := by omega
      subst this
      rw [h0]
      have := eh1; rw [dot_V5 _ _ lh1] at this
      simpa [dotProduct] using this)
    (by
      rw [h1]
      have := eh2; rw [dot_V5 _ _ lh2] at this
      simpa [dotProduct] using this)
    (Flag.proj_ne_zero v hs hF 1 (by norm_num)) (Flag.proj_ne_zero v hs hF 2 (by norm_num))
    (by rw [eDm]; exact hDm)
  rw [eDm, eN, eA, eD] at key
  exact key


theorem two_dist_le (x D : Int) (hD : 0 < D) : 0 ≤ dist x D ∧ 2 * dist x D ≤ D := by
  have h0 := Int.emod_nonneg x hD.ne'
  have h1 := Int.emod_lt_of_pos x hD
  unfold dist
  constructor
  · exact le_min h0 (by omega)
  · rcases min_choice (x % D) (D - x % D) with h | h <;> rw [h] <;>
      [have := min_le_right (x % D) (D - x % D); have := min_le_left (x % D) (D - x % D)] <;> omega

/-- **Lemma 14.1(b) (KZ clause) for flags through a certified rep:** `3 D² ≤ 4 Dm N`. -/
theorem kz_rep (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) :
    3 * R.D * R.D ≤ 4 * R.Dm * adjN R ((M3 R.b *ᵥ hs 2) 0) ((M3 R.b *ᵥ hs 2) 1) ((M3 R.b *ᵥ hs 2) 2) := by
  have key := rplus_rep R hR v hs hF h0 h1
  have hD : 0 < R.D := by
    simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR; tauto
  obtain ⟨d0, d1⟩ := two_dist_le ((M3 R.b *ᵥ hs 2) 0 * R.ab.getD 0 0 + (M3 R.b *ᵥ hs 2) 1 * R.ab.getD 1 0 +
        (M3 R.b *ᵥ hs 2) 2 * R.ab.getD 2 0) R.D hD
  nlinarith

end Gen5

namespace Gen5.Flag

open RealInnerProductSpace Matrix

variable {n : ℕ}

/-- coefficients against an independent family are unique -/
theorem coef_eq {m : ℕ} {f : Fin m → E n} (hli : LinearIndependent ℝ f) (a b : Fin m → ℝ)
    (h : ∑ i, a i • f i = ∑ i, b i • f i) : a = b := by
  have h0 : ∑ i, (a i - b i) • f i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  funext i
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 i)

/-- integer vectors of `L(v)` written in the flag, as real combinations -/
theorem emb_flag (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (h : Fin n → ℤ) (hh : h ∈ Lrel v) :
    ∃ c : Fin (n - 1) → ℤ, emb h = ∑ i, (c i : ℝ) • emb (hs i) := by
  obtain ⟨c, rfl⟩ := hF.span h hh
  refine ⟨c, ?_⟩
  ext j; simp [emb, Finset.sum_apply]

/-- `Lsp (k+1)` elements written over all of `Fin (n-1)` with zero tail -/
theorem Lsp_coef (hs : ℕ → Fin n → ℤ) (k : ℕ) (hk : k + 1 ≤ n - 1) (y : E n) (hy : y ∈ Lsp hs (k + 1)) :
    ∃ a : Fin (n - 1) → ℝ, (∀ i : Fin (n - 1), k + 1 ≤ (i : ℕ) → a i = 0) ∧ y = ∑ i, a i • emb (hs i) := by
  rw [Lsp_eq, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨c, rfl⟩ := hy
  refine ⟨fun i => if h : (i : ℕ) < k + 1 then c ⟨i, h⟩ else 0, fun i hi => by simp; omega, ?_⟩
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))]
  · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hk h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.castLE, j.2]
  · intro i _ hi
    have : ¬ (i : ℕ) < k + 1 := by
      intro h; apply hi; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨i, h⟩, rfl⟩
    simp [this]

theorem inner_emb (h u : Fin n → ℤ) : ⟪emb h, emb u⟫ = ((∑ i, h i * u i : ℤ) : ℝ) := by
  rw [emb_eq, emb_eq, inner_tl]; simp [dotProduct]

theorem emb_single (hs : ℕ → Fin n → ℤ) (i0 : Fin (n - 1)) :
    emb (hs i0) = ∑ i, (if i = i0 then (1 : ℝ) else 0) • emb (hs i) := by
  simp

/-- **Primitivity of the child class.** If `Bz` has an integer right inverse and its real kernel (on integer
vectors) lies in `L_{k+1}`, then `Bz h_{k+2}` is primitive: any common factor `g` divides `1`. -/
theorem prim_child (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (k : ℕ) (hk : k + 1 < n - 1)
    {d : ℕ} (Bz : Matrix (Fin d) (Fin n) ℤ) (X : Matrix (Fin n) (Fin d) ℤ) (hBX : Bz * X = 1)
    (hker : ∀ y : Fin n → ℤ, Bz *ᵥ y = 0 → emb y ∈ Lsp hs (k + 1))
    (g : ℤ) (w : Fin d → ℤ) (hc : Bz *ᵥ hs (k + 1) = g • w) : g ∣ 1 := by
  set i0 : Fin (n - 1) := ⟨k + 1, hk⟩
  have hi0 : hs i0 = hs (k + 1) := rfl
  set x := X *ᵥ w
  have hx : Bz *ᵥ x = w := by simp only [x, mulVec_mulVec, hBX, one_mulVec]
  set y := g • x - hs (k + 1)
  have hy0 : Bz *ᵥ y = 0 := by simp only [y, mulVec_sub, mulVec_smul, hx, hc, sub_self]
  obtain ⟨a, ha0, hay⟩ := Lsp_coef hs k (by omega) (emb y) (hker y hy0)
  have hyL : y ∈ Lrel v := by
    have : ⟪emb y, emb v⟫ = 0 := by
      rw [hay, sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_smul_left, inner_emb, hF.mem i i.2]; simp
    rw [inner_emb] at this
    exact_mod_cast this
  obtain ⟨cy, hcy⟩ := emb_flag v hs hF y hyL
  have hacy := coef_eq hF.indep _ _ (hay.symm.trans hcy)
  have cy0 : (cy i0 : ℝ) = 0 := by rw [← congrFun hacy i0]; exact ha0 i0 (le_refl _)
  by_cases hg : g = 0
  · exfalso
    have e : emb y = ∑ i, (-(if i = i0 then (1 : ℝ) else 0)) • emb (hs i) := by
      simp only [y, hg, zero_smul, zero_sub]
      have : emb (-hs (k + 1)) = -emb (hs (k + 1)) := by ext j; simp [emb]
      rw [this, ← hi0, emb_single hs i0]
      simp [Finset.sum_neg_distrib, neg_smul]
    have := congrFun (coef_eq hF.indep _ _ (hcy.symm.trans e)) i0
    rw [cy0] at this; simp at this
  · have hxL : x ∈ Lrel v := by
      have h1 : ∑ j, (g • x) j * v j = 0 := by
        have hh := hF.mem (k + 1) hk
        have e : g • x = y + hs (k + 1) := by simp [y]
        rw [e]; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [hyL, hh, add_zero]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h1
      exact (mul_eq_zero.1 h1).resolve_left hg
    obtain ⟨cx, hcx⟩ := emb_flag v hs hF x hxL
    have e : ∑ i, ((g : ℝ) * cx i) • emb (hs i) =
        ∑ i, ((cy i : ℝ) + if i = i0 then 1 else 0) • emb (hs i) := by
      have h1 : emb (g • x) = emb y + emb (hs (k + 1)) := by
        have : g • x = y + hs (k + 1) := by simp [y]
        rw [this]; ext j; simp [emb]
      rw [emb_smul, hcx, hcy, ← hi0, emb_single hs i0, Finset.smul_sum] at h1
      simp only [smul_smul, ← Finset.sum_add_distrib, ← add_smul] at h1
      exact h1
    have := congrFun (coef_eq hF.indep _ _ e) i0
    rw [cy0] at this; simp at this
    exact ⟨cx i0, by exact_mod_cast this.symm⟩

/-- the integer kernel of rows spanning `(L_{k+1})ᗮ` lies in `L_{k+1}` -/
theorem ker_of_span {d : ℕ} (hs : ℕ → Fin n → ℤ) (k : ℕ) (Bz : Matrix (Fin d) (Fin n) ℤ)
    (hspan : Submodule.span ℝ (Set.range fun i => tl ((Bz.map (Int.cast : ℤ → ℝ)) i)) = (Lsp hs (k + 1))ᗮ)
    (y : Fin n → ℤ) (hy : Bz *ᵥ y = 0) : emb y ∈ Lsp hs (k + 1) := by
  rw [← Submodule.orthogonal_orthogonal (Lsp hs (k + 1)), ← hspan, Submodule.mem_orthogonal']
  intro u hu
  refine Submodule.span_induction (p := fun u _ => ⟪emb y, u⟫ = 0) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, rfl⟩
    rw [real_inner_comm, emb_eq, inner_tl]
    have := congrFun hy i
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    simp only [dotProduct, map_apply]; exact_mod_cast this
  · simp
  · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
  · intro r a _ ha; rw [inner_smul_right, ha, mul_zero]

end Gen5.Flag

namespace Gen5

open Matrix

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (d : α) (k : ℕ) (hk : k < l.length) (e : β) :
    (l.map f).getD k e = f (l.getD k d) := by
  simp [List.getD, hk]

/-- **Primitivity clause of `keepI`** for flags through a certified rep. -/
theorem gcd_rep (R : Rep) (hR : repDataOK R = true) (v : Fin 5 → ℤ) (hs : ℕ → Fin 5 → ℤ)
    (hF : Flag.IsFlag v hs) (h0 : hs 0 = V5 R.h1) (h1 : hs 1 = V5 R.h2) :
    Nat.gcd (Nat.gcd ((M3 R.b *ᵥ hs 2) 0).natAbs ((M3 R.b *ᵥ hs 2) 1).natAbs) ((M3 R.b *ᵥ hs 2) 2).natAbs = 1 := by
  simp only [repDataOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hR
  have lh1 : R.h1.length = 5 := by tauto
  have lh2 : R.h2.length = 5 := by tauto
  have lb : R.b.length = 3 := by tauto
  have lrow : ∀ x ∈ R.b, x.length = 5 := hR.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hort : ∀ x ∈ R.b, dot x R.h1 = 0 ∧ dot x R.h2 = 0 := hR.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have eh1 : dot R.e R.h1 = 0 := by tauto
  have he5 : R.e.length = 5 := by tauto
  have eh2 : dot R.e R.h2 = 1 := by tauto
  have hg : R.g = flat (gram R.b) := by tauto
  have hadj : R.adj = adj3 R.g := by tauto
  have hDdef : R.D = det3 R.g := by tauto
  have hD : 0 < R.D := by tauto
  have hDmdef : R.Dm = det4 (flat (gram (R.b ++ [R.e]))) := by tauto
  have hDm : 0 < R.Dm := by tauto
  have hab : R.ab = matVec (rows3 R.adj) (matVec R.b R.e) := by tauto
  obtain ⟨r0, r1, r2, hb⟩ := List.length_eq_three.1 lb
  have l0 : r0.length = 5 := lrow r0 (by simp [hb])
  have l1 : r1.length = 5 := lrow r1 (by simp [hb])
  have l2 : r2.length = 5 := lrow r2 (by simp [hb])
  have o0 := hort r0 (by simp [hb])
  have o1 := hort r1 (by simp [hb])
  have o2 := hort r2 (by simp [hb])
  set Bz := M3 R.b with hBz
  have hrow : ∀ i : Fin 3, (fun j => Bz i j) = V5 (R.b.getD i []) := fun i => rfl
  -- Gram entries
  have hGe : ∀ i j : Fin 3, (Bz * Bzᵀ) i j = dot (R.b.getD i []) (R.b.getD j []) := by
    intro i j
    have lj : (R.b.getD j []).length = 5 := by
      fin_cases j <;> simp [hb, l0, l1, l2]
    rw [dot_V5 _ _ lj, mul_apply]; rfl
  have c10 : dot r1 r0 = dot r0 r1 := dot_comm _ _
  have c20 : dot r2 r0 = dot r0 r2 := dot_comm _ _
  have c21 : dot r2 r1 = dot r1 r2 := dot_comm _ _
  have hG3 : Bz * Bzᵀ = !![dot r0 r0, dot r0 r1, dot r0 r2; dot r0 r1, dot r1 r1, dot r1 r2;
      dot r0 r2, dot r1 r2, dot r2 r2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hGe, hb, c10, c20, c21]
  have hgl : R.g = [dot r0 r0, dot r0 r1, dot r0 r2, dot r0 r1, dot r1 r1, dot r1 r2,
      dot r0 r2, dot r1 r2, dot r2 r2] := by
    rw [hg, hb]; simp [gram, flat, c10, c20, c21]
  have eD : (Bz * Bzᵀ).det = R.D := by
    rw [hG3, det_fin_three, hDdef, hgl]; simp [det3]; ring
  have hβ : Bz *ᵥ V5 R.e = ![dot r0 R.e, dot r1 R.e, dot r2 R.e] := by
    ext i; fin_cases i <;> simp [mulVec, ← dot_V5 _ _ he5, hrow, hb] <;> rfl
  -- the flag hypotheses of `rplus_link_int`
  have hGu : IsUnit ((Bz.map (Int.cast : ℤ → ℝ)) * (Bz.map (Int.cast : ℤ → ℝ))ᵀ).det := by
    have : (Bz.map (Int.cast : ℤ → ℝ)) * (Bz.map (Int.cast : ℤ → ℝ))ᵀ = (Bz * Bzᵀ).map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [mul_apply, transpose_apply]
    rw [this, show ((Bz * Bzᵀ).map (Int.cast : ℤ → ℝ)) = (Int.castRingHom ℝ).mapMatrix (Bz * Bzᵀ) from rfl,
      ← RingHom.map_det, eD]
    exact isUnit_iff_ne_zero.2 (by simp; exact hD.ne')
  have hspan := Flag.rows_span v hs hF 1 (by norm_num) (d := 3) (by norm_num) _ hGu (by
    intro i j hj
    rw [Flag.emb_eq, Flag.inner_tl]
    have hji : j = 0 ∨ j = 1 := by omega
    have hrowi : (fun k => ((Bz.map (Int.cast : ℤ → ℝ)) i k)) = fun k => ((V5 (R.b.getD i []) k : ℤ) : ℝ) := rfl
    have hli : (R.b.getD i []) ∈ R.b := by
      fin_cases i <;> simp [hb]
    rcases hji with rfl | rfl
    · rw [h0]
      have := (hort _ hli).1
      rw [dot_V5 _ _ lh1] at this
      simp only [dotProduct, map_apply] at this ⊢
      exact_mod_cast this
    · rw [h1]
      have := (hort _ hli).2
      rw [dot_V5 _ _ lh2] at this
      simp only [dotProduct, map_apply] at this ⊢
      exact_mod_cast this)
  have hX : rightInvOK R.b R.X 3 = true := by tauto
  simp only [rightInvOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hX
  obtain ⟨⟨hXl, hXr⟩, hXe⟩ := hX
  set MX : Matrix (Fin 5) (Fin 3) ℤ := fun i j => (R.X.getD i []).getD j 0
  have hBX : Bz * MX = 1 := by
    ext i j
    have hl : (R.X.map fun row => row.getD (j : ℕ) 0).length = 5 := by simp [hXl]
    have := hXe i i.2 j j.2
    rw [dot_V5 _ _ hl] at this
    rw [mul_apply, one_apply]
    have e : ∀ k : Fin 5, V5 (R.X.map fun row => row.getD (j : ℕ) 0) k = MX k j := by
      intro k; simp only [V5, MX]
      rw [getD_map_lt _ _ [] _ (by rw [hXl]; exact k.2)]
    simp only [dotProduct, e] at this
    rw [show (∑ k, Bz i k * MX k j) = ∑ k, V5 (R.b.getD i []) k * MX k j from rfl, this]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Fin.val_eq_val]
  set c := Bz *ᵥ hs 2
  set G := Nat.gcd (Nat.gcd (c 0).natAbs (c 1).natAbs) (c 2).natAbs
  have hdv : ∀ i : Fin 3, (G : ℤ) ∣ c i := by
    intro i; rw [Int.natCast_dvd]
    fin_cases i
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · exact Nat.gcd_dvd_right _ _
  have hc : Bz *ᵥ hs (1 + 1) = (G : ℤ) • fun i => c i / G := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul]
    rw [Int.mul_ediv_cancel' (hdv i)]
  have := Flag.prim_child v hs hF 1 (by norm_num) Bz MX hBX (Flag.ker_of_span hs 1 Bz hspan) _ _ hc
  exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 this)

end Gen5
