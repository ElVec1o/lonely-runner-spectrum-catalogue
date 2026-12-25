import LRSpectrumFull.Sext6.Gen5.Flag
import LRSpectrumFull.Sext6.Gen5.Gram

/-!
# Gen5: from flags to the checker's integer quantities (2026-12-10)

`proj_rows`: if the rows of `B` span a subspace `K`, the projection onto `K` is `Bᵀ (B Bᵀ)⁻¹ B`.
-/

namespace Gen5.Flag

open RealInnerProductSpace Matrix

variable {n : ℕ}

def tl (x : Fin n → ℝ) : E n := WithLp.toLp 2 x

theorem inner_tl (x y : Fin n → ℝ) : ⟪tl x, tl y⟫ = x ⬝ᵥ y := by
  simp [tl, PiLp.inner_apply, dotProduct, mul_comm]

theorem tl_sub (x y : Fin n → ℝ) : tl (x - y) = tl x - tl y := rfl

theorem tl_mulVec_transpose {d : ℕ} (B : Matrix (Fin d) (Fin n) ℝ) (l : Fin d → ℝ) :
    tl (Bᵀ *ᵥ l) = ∑ i, l i • tl (B i) := by
  ext j
  simp [tl, mulVec, dotProduct, transpose_apply, mul_comm]

theorem proj_rows {d : ℕ} (B : Matrix (Fin d) (Fin n) ℝ) (K : Submodule ℝ (E n))
    (hspan : Submodule.span ℝ (Set.range fun i => tl (B i)) = K) (hG : IsUnit (B * Bᵀ).det)
    (x : Fin n → ℝ) :
    K.starProjection (tl x) = tl (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ x))) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [← hspan, tl_mulVec_transpose]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.mem_orthogonal']
    intro w hw
    rw [← hspan] at hw
    have hrow : ∀ i, ⟪tl x - tl (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ x))), tl (B i)⟫ = 0 := by
      intro i
      rw [← tl_sub, inner_tl]
      have h := congrFun (proj_orth B hG x) i
      simp only [mulVec, Pi.zero_apply] at h
      rw [dotProduct_comm]; exact h
    have hle : Submodule.span ℝ (Set.range fun i => tl (B i)) ≤
        (ℝ ∙ (tl x - tl (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ x)))))ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hrow i)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hw)

theorem emb_eq (h : Fin n → ℤ) : emb h = tl (fun i => (h i : ℝ)) := rfl

theorem norm_sq_tl (x : Fin n → ℝ) : ‖tl x‖ ^ 2 = x ⬝ᵥ x := by
  rw [← real_inner_self_eq_norm_sq, inner_tl]

theorem bilin_adj {d : Type*} [Fintype d] [DecidableEq d] (G : Matrix d d ℝ) (hG : IsUnit G.det) (c β : d → ℝ) :
    c ⬝ᵥ (G⁻¹ *ᵥ β) = (c ⬝ᵥ (G.adjugate *ᵥ β)) / G.det := by
  rw [inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp [hG.ne_zero]

/-- **R+ link.** Setting: `B` (rows spanning `(Lsp hs (k+1))ᗮ`), `e` with `e·h_j = 0` (`j < k`) and `e·h_{k+1} = 1`
(0-based: `hs k`), child `h = hs (k+1)`, `c = B h`, `β = B e`, `G = B Bᵀ`, `D = det G`, `N = cᵀ adj c`,
`A = cᵀ adj β`, `Dm = D (e·e − βᵀ G⁻¹ β)` (the bordered Gram determinant, `det_bordered`). Then
`mm (k+1) = N/D`, `mm k = D/Dm`, and `μ = h·e − A/D`; hence the R+ inequality of `flag_rplus`. -/
theorem rplus_link (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (k : ℕ) (hk : k + 1 < n - 1)
    {d : ℕ} (B : Matrix (Fin d) (Fin n) ℝ) (hspan : Submodule.span ℝ (Set.range fun i => tl (B i)) = (Lsp hs (k + 1))ᗮ)
    (hG : IsUnit (B * Bᵀ).det) (e : Fin n → ℤ) (he0 : ∀ j, j < k → ∑ i, e i * hs j i = 0)
    (he1 : ∑ i, e i * hs k i = 1)
    (hg : proj hs k (emb (hs k)) ≠ 0) (hp : proj hs (k + 1) (emb (hs (k + 1))) ≠ 0) :
    let G := B * Bᵀ
    let c := B *ᵥ (fun i => (hs (k + 1) i : ℝ))
    let β := B *ᵥ (fun i => (e i : ℝ))
    let D := G.det
    let N := c ⬝ᵥ (G.adjugate *ᵥ c)
    let A := c ⬝ᵥ (G.adjugate *ᵥ β)
    let Dm := D * ((fun i => (e i : ℝ)) ⬝ᵥ (fun i => (e i : ℝ)) - β ⬝ᵥ (G⁻¹ *ᵥ β))
    ∀ a0 : ℤ, (1 - (A / D - a0) ^ 2) * (D / Dm) ≤ N / D := by
  intro G c β D N A Dm a0
  set K := (Lsp hs (k + 1))ᗮ
  set g := proj hs k (emb (hs k))
  set ev : Fin n → ℝ := fun i => (e i : ℝ)
  set hv : Fin n → ℝ := fun i => (hs (k + 1) i : ℝ)
  have hD : D ≠ 0 := hG.ne_zero
  -- (a) m_{k+2} = N / D
  have ha : mm hs (k + 1) = N / D := by
    simp only [mm, proj]
    rw [emb_eq, proj_rows B K hspan hG, norm_sq_tl, proj_sq B hG]
    rw [eq_div_iff hD, mul_comm]
    exact det_mul_quad_inv G hG c
  -- e_par and w = e - e_par
  set epar := K.starProjection (tl ev)
  have hepar : epar = tl (Bᵀ *ᵥ (G⁻¹ *ᵥ β)) := proj_rows B K hspan hG ev
  set w := tl ev - epar
  have hwL : w ∈ Lsp hs (k + 1) := by
    have h := Submodule.sub_starProjection_mem_orthogonal (K := K) (tl ev)
    rwa [Submodule.orthogonal_orthogonal] at h
  have hinner_e : ∀ j, ⟪tl ev, emb (hs j)⟫ = ∑ i, e i * hs j i := by
    intro j; rw [emb_eq, inner_tl]; simp [dotProduct, ev]
  have hev_perp : tl ev ∈ (Lsp hs k)ᗮ := by
    rw [Submodule.mem_orthogonal']
    have hle : Lsp hs k ≤ (ℝ ∙ tl ev)ᗮ := by
      rw [Lsp, Submodule.span_le]
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
        rw [hinner_e]; exact_mod_cast he0 j hj)
    intro u hu
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hu)
  have hLle : Lsp hs k ≤ Lsp hs (k + 1) := by rw [Lsp_succ]; exact le_sup_right
  have hepar_perp : epar ∈ (Lsp hs k)ᗮ :=
    Submodule.orthogonal_le hLle (Submodule.starProjection_apply_mem K _)
  have hw_perp : w ∈ (Lsp hs k)ᗮ := Submodule.sub_mem _ hev_perp hepar_perp
  -- w = t g
  obtain ⟨t, ht⟩ : ∃ t : ℝ, w = t • g := by
    rw [Lsp_succ] at hwL
    obtain ⟨s, hs', l, hl, hsl⟩ := Submodule.mem_sup.1 hwL
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hs'
    refine ⟨t, ?_⟩
    have h1 : proj hs k w = w := (Submodule.starProjection_eq_self_iff).2 hw_perp
    have h2 : proj hs k l = 0 := by
      simp only [proj]
      exact (Submodule.starProjection_orthogonal_apply_eq_zero hl)
    rw [← h1, ← hsl]
    simp only [proj, map_add, map_smul] at h2 ⊢
    rw [h2, add_zero]; rfl
  have hgg : ⟪g, emb (hs k)⟫ = ‖g‖ ^ 2 := by
    have h4 : ⟪emb (hs k) - g, g⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (sub_proj_mem hs k _) (proj_mem hs k _)
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at h4; linarith
  have hwh : ⟪w, emb (hs k)⟫ = 1 := by
    have h1 : ⟪epar, emb (hs k)⟫ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (mem_Lsp_succ hs k) (Submodule.starProjection_apply_mem K _)
    simp only [w, inner_sub_left, h1, sub_zero, hinner_e, he1]; norm_num
  have hg2 : 0 < ‖g‖ ^ 2 := by positivity
  have ht' : t = 1 / ‖g‖ ^ 2 := by
    rw [ht, inner_smul_left, hgg] at hwh
    simp only [RCLike.conj_to_real] at hwh
    field_simp; linarith
  -- |w|² = e·e − βᵀG⁻¹β
  have hw2 : ‖w‖ ^ 2 = ev ⬝ᵥ ev - β ⬝ᵥ (G⁻¹ *ᵥ β) := by
    have horth : ⟪w, epar⟫ = 0 := by
      have hwK : w ∈ Kᗮ := by
        have h := Submodule.sub_starProjection_mem_orthogonal (K := K) (tl ev); exact h
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem K _) hwK
    have hsum : ‖tl ev‖ ^ 2 = ‖w‖ ^ 2 + ‖epar‖ ^ 2 := by
      have : tl ev = w + epar := by simp [w]
      rw [this, norm_add_sq_real, horth]; ring
    have hpar : ‖epar‖ ^ 2 = β ⬝ᵥ (G⁻¹ *ᵥ β) := by rw [hepar, norm_sq_tl, proj_sq B hG]
    rw [norm_sq_tl] at hsum; linarith
  -- (b) m_{k+1} = D / Dm
  have hb : mm hs k = D / Dm := by
    have hwn : ‖w‖ ^ 2 = 1 / ‖g‖ ^ 2 := by
      rw [ht, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ht']; field_simp
    have hw2' : ev ⬝ᵥ ev - β ⬝ᵥ (G⁻¹ *ᵥ β) = 1 / ‖g‖ ^ 2 := by rw [← hw2, hwn]
    simp only [Dm, mm]
    rw [show ((fun i => (e i : ℝ)) ⬝ᵥ fun i => (e i : ℝ)) = ev ⬝ᵥ ev from rfl, hw2']
    field_simp
    rfl
  -- (c) μ = h·e − A/D
  have hc : ⟪proj hs k (emb (hs (k + 1))), g⟫ / ‖g‖ ^ 2 = (∑ i, hs (k + 1) i * e i : ℤ) - A / D := by
    have h1 : ⟪proj hs k (emb (hs (k + 1))), g⟫ = ⟪emb (hs (k + 1)), g⟫ := by
      have : ⟪emb (hs (k + 1)) - proj hs k (emb (hs (k + 1))), g⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (sub_proj_mem hs k _) (proj_mem hs k _)
      rw [inner_sub_left] at this; linarith
    have h2 : ⟪emb (hs (k + 1)), g⟫ / ‖g‖ ^ 2 = ⟪emb (hs (k + 1)), w⟫ := by
      rw [ht, ht', inner_smul_right]; ring
    have h3 : ⟪emb (hs (k + 1)), epar⟫ = A / D := by
      rw [hepar, emb_eq, inner_tl, dotProduct_mulVec, vecMul_transpose]
      exact bilin_adj G hG c β
    rw [h1, h2, inner_sub_right, h3, emb_eq, inner_tl]
    simp [dotProduct, ev]
  have key := flag_rplus v hs hF k hk hg hp ((∑ i, hs (k + 1) i * e i) - a0)
  rw [hc, ha, hb] at key
  have e2 : ((∑ i, hs (k + 1) i * e i : ℤ) - A / D - (((∑ i, hs (k + 1) i * e i) - a0 : ℤ) : ℝ)) ^ 2 =
      (A / D - a0) ^ 2 := by push_cast; ring
  rw [e2] at key
  exact key

end Gen5.Flag

namespace Gen5.Flag

open RealInnerProductSpace Matrix

variable {n : ℕ}

/-- **R+ link, integer matrix form.** `Bz` integer rows spanning `(L_{k+1})ᗮ`; all quantities integers. -/
theorem rplus_link_int (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (k : ℕ) (hk : k + 1 < n - 1)
    {d : ℕ} (Bz : Matrix (Fin d) (Fin n) ℤ)
    (hspan : Submodule.span ℝ (Set.range fun i => tl ((Bz.map (Int.cast : ℤ → ℝ)) i)) = (Lsp hs (k + 1))ᗮ)
    (hD : 0 < (Bz * Bzᵀ).det) (e : Fin n → ℤ) (he0 : ∀ j, j < k → ∑ i, e i * hs j i = 0)
    (he1 : ∑ i, e i * hs k i = 1)
    (hg : proj hs k (emb (hs k)) ≠ 0) (hp : proj hs (k + 1) (emb (hs (k + 1))) ≠ 0)
    (hDm : 0 < (Bz * Bzᵀ).det * (e ⬝ᵥ e) - (Bz *ᵥ e) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ e))) :
    (Bz * Bzᵀ).det * (Bz * Bzᵀ).det ≤
      ((Bz *ᵥ hs (k + 1)) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ hs (k + 1)))) *
        ((Bz * Bzᵀ).det * (e ⬝ᵥ e) - (Bz *ᵥ e) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ e))) +
      dist ((Bz *ᵥ hs (k + 1)) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ e))) (Bz * Bzᵀ).det *
      dist ((Bz *ᵥ hs (k + 1)) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ e))) (Bz * Bzᵀ).det := by
  set f : ℤ →+* ℝ := Int.castRingHom ℝ
  set B : Matrix (Fin d) (Fin n) ℝ := Bz.map (Int.cast : ℤ → ℝ)
  have hBG : B * Bᵀ = (Bz * Bzᵀ).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp [B, mul_apply, transpose_apply]
  have hdet : (B * Bᵀ).det = ((Bz * Bzᵀ).det : ℝ) := by
    rw [hBG]; exact (RingHom.map_det f _).symm
  have hadj : (B * Bᵀ).adjugate = (Bz * Bzᵀ).adjugate.map (Int.cast : ℤ → ℝ) := by
    rw [hBG]; exact (RingHom.map_adjugate f _).symm
  have hGu : IsUnit (B * Bᵀ).det := by
    rw [hdet]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hD.ne')
  have hmv : ∀ (M : Matrix (Fin d) (Fin n) ℤ) (x : Fin n → ℤ),
      (M.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i => (x i : ℝ)) = fun i => ((M *ᵥ x) i : ℝ) := by
    intro M x; funext i; simp [mulVec, dotProduct]
  have hmv2 : ∀ (M : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ℤ),
      (M.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i => (x i : ℝ)) = fun i => ((M *ᵥ x) i : ℝ) := by
    intro M x; funext i; simp [mulVec, dotProduct]
  have hdp : ∀ {m : Type} [Fintype m] (x y : m → ℤ), (fun i => (x i : ℝ)) ⬝ᵥ (fun i => (y i : ℝ)) = ((x ⬝ᵥ y : ℤ) : ℝ) := by
    intro m _ x y; simp [dotProduct]
  have key := rplus_link v hs hF k hk B hspan hGu e he0 he1 hg hp
  simp only at key
  rw [hmv, hmv, hadj, hdet, hmv2, hmv2, hdp, hdp] at key
  -- `Dm` with the inverse: `D (e·e − βᵀG⁻¹β) = D e·e − βᵀ adj β`
  have hinv := bilin_adj (B * Bᵀ) hGu (fun i => ((Bz *ᵥ e) i : ℝ)) (fun i => ((Bz *ᵥ e) i : ℝ))
  rw [hadj, hdet, hmv2, hdp] at hinv
  rw [hinv] at key
  simp only [hdp] at key
  have hDr : ((Bz * Bzᵀ).det : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have eDm : ((Bz * Bzᵀ).det : ℝ) * (((e ⬝ᵥ e : ℤ) : ℝ) - (((Bz *ᵥ e) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ e)) : ℤ) : ℝ) /
      ((Bz * Bzᵀ).det : ℝ)) =
      (((Bz * Bzᵀ).det * (e ⬝ᵥ e) - (Bz *ᵥ e) ⬝ᵥ ((Bz * Bzᵀ).adjugate *ᵥ (Bz *ᵥ e)) : ℤ) : ℝ) := by
    rw [mul_sub, mul_div_cancel₀ _ hDr, Int.cast_sub, Int.cast_mul]
  rw [eDm] at key
  exact rplus_int _ _ _ _ hD hDm key

end Gen5.Flag
