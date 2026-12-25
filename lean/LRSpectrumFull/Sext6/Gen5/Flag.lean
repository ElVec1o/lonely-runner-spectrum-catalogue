import Mathlib.Analysis.InnerProductSpace.PiL2
import LRSpectrumFull.Sext6.Gen5.Rplus

/-!
# Gen5: flags of a speed vector (YGB Section 14.1), generic in `n`   (2026-12-10)

`hs : ℕ → ℤⁿ` lists `h₁, h₂, …` (0-based: `hs i = h_{i+1}`); `Lsp hs k = span_ℝ {h₁,…,h_k}` and
`π_k = ` orthogonal projection onto `(Lsp hs k)ᗮ`. A flag of `v` (`IsFlag`) is a basis of `L(v) = {h : h·v = 0}`
such that `π_{k}(h_{k+1})` is a shortest nonzero vector of `π_k(L(v))`.

Proved here: the Gram–Schmidt step `proj_succ` (`π_{k+1} x = π_k x − μ g`, `g = π_k h_{k+1}`), and
**R+ for flags** (`flag_rplus`): `m_{k+2} ≥ (1 − (μ − a)²) m_{k+1}` for every integer `a`
(YGB Lemma 14.1(a) stopped one step early; with `a` nearest to `μ` this is the internal stage-3 note's R+).
-/

namespace Gen5.Flag

open RealInnerProductSpace

variable {n : ℕ}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def emb (h : Fin n → ℤ) : E n := WithLp.toLp 2 (fun i => (h i : ℝ))

theorem emb_sub (h h' : Fin n → ℤ) : emb (h - h') = emb h - emb h' := by
  ext i; simp [emb]

theorem emb_smul (a : ℤ) (h : Fin n → ℤ) : emb (a • h) = (a : ℝ) • emb h := by
  ext i; simp [emb]

/-- the lattice of relations of `v` -/
def Lrel (v : Fin n → ℤ) : Set (Fin n → ℤ) := {h | ∑ i, h i * v i = 0}

theorem Lrel_sub_smul (v h h' : Fin n → ℤ) (a : ℤ) (hh : h ∈ Lrel v) (hh' : h' ∈ Lrel v) :
    h - a • h' ∈ Lrel v := by
  simp only [Lrel, Set.mem_setOf_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hh, hh', mul_zero, sub_zero]

/-- `span_ℝ {h₁, …, h_k}` -/
def Lsp (hs : ℕ → Fin n → ℤ) (k : ℕ) : Submodule ℝ (E n) :=
  Submodule.span ℝ (((Finset.range k).image (fun j => emb (hs j)) : Finset (E n)) : Set (E n))

theorem Lsp_succ (hs : ℕ → Fin n → ℤ) (k : ℕ) :
    Lsp hs (k + 1) = Submodule.span ℝ {emb (hs k)} ⊔ Lsp hs k := by
  rw [Lsp, Lsp, Finset.range_add_one, Finset.image_insert, Finset.coe_insert, Submodule.span_insert]

theorem mem_Lsp_succ (hs : ℕ → Fin n → ℤ) (k : ℕ) : emb (hs k) ∈ Lsp hs (k + 1) := by
  rw [Lsp_succ]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)

/-- `π_k` : projection onto `(Lsp hs k)ᗮ` -/
noncomputable def proj (hs : ℕ → Fin n → ℤ) (k : ℕ) (x : E n) : E n := (Lsp hs k)ᗮ.starProjection x

theorem proj_mem (hs : ℕ → Fin n → ℤ) (k : ℕ) (x : E n) : proj hs k x ∈ (Lsp hs k)ᗮ :=
  Submodule.starProjection_apply_mem _ x

theorem sub_proj_mem (hs : ℕ → Fin n → ℤ) (k : ℕ) (x : E n) : x - proj hs k x ∈ Lsp hs k := by
  have h := Submodule.sub_starProjection_mem_orthogonal (K := (Lsp hs k)ᗮ) x
  rwa [Submodule.orthogonal_orthogonal] at h

/-- **Gram–Schmidt step.** -/
theorem proj_succ (hs : ℕ → Fin n → ℤ) (k : ℕ) (x : E n) (hg : proj hs k (emb (hs k)) ≠ 0) :
    proj hs (k + 1) x = proj hs k x -
      (⟪proj hs k x, proj hs k (emb (hs k))⟫ / ‖proj hs k (emb (hs k))‖ ^ 2) • proj hs k (emb (hs k)) := by
  set g := proj hs k (emb (hs k))
  set μ := ⟪proj hs k x, g⟫ / ‖g‖ ^ 2
  have hg2 : ‖g‖ ^ 2 ≠ 0 := by positivity
  show (Lsp hs (k + 1))ᗮ.starProjection x = _
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · -- the candidate is orthogonal to `Lsp (k+1)`
    rw [Lsp_succ, Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨s, hs', w, hw, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs'
    have h1 : ⟪w, proj hs k x⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hw (proj_mem hs k x)
    have h2 : ⟪w, g⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hw (proj_mem hs k _)
    -- `emb (hs k) = g + (emb (hs k) - g)` with the second part in `Lsp k`
    have h3 : ⟪emb (hs k) - g, proj hs k x⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (sub_proj_mem hs k _) (proj_mem hs k x)
    have h4 : ⟪emb (hs k) - g, g⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (sub_proj_mem hs k _) (proj_mem hs k _)
    have e3 : ⟪emb (hs k), proj hs k x⟫ = ⟪g, proj hs k x⟫ := by
      rw [inner_sub_left] at h3; linarith
    have e4 : ⟪emb (hs k), g⟫ = ‖g‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at h4; linarith
    simp only [inner_add_left, inner_smul_left, inner_sub_right, inner_smul_right, h1, h2, e3, e4,
      RCLike.conj_to_real]
    have hμ : ⟪g, proj hs k x⟫ = μ * ‖g‖ ^ 2 := by
      simp only [μ]; rw [real_inner_comm]; field_simp
    rw [hμ]; ring
  · -- the difference lies in `Lsp (k+1)`
    rw [Submodule.orthogonal_orthogonal]
    have e : x - (proj hs k x - μ • g) = (x - proj hs k x) + μ • (emb (hs k) - (emb (hs k) - g)) := by
      simp only [sub_sub_cancel]; abel
    rw [e]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (mem_Lsp_succ hs k) ?_))
    · rw [Lsp_succ]; exact Submodule.mem_sup_right (sub_proj_mem hs k x)
    · rw [Lsp_succ]; exact Submodule.mem_sup_right (sub_proj_mem hs k _)

/-- A flag of `v`: a basis of `L(v)` (here: elements of `L(v)`, independent, spanning over `ℤ`), such that
`π_k(h_{k+1})` is a shortest nonzero vector of `π_k(L(v))`, `0 ≤ k < n-1`. -/
structure IsFlag (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) : Prop where
  mem : ∀ i, i < n - 1 → hs i ∈ Lrel v
  indep : LinearIndependent ℝ (fun i : Fin (n - 1) => emb (hs i))
  span : ∀ h ∈ Lrel v, ∃ c : Fin (n - 1) → ℤ, h = ∑ i, c i • hs i
  short : ∀ k, k < n - 1 → ∀ h ∈ Lrel v, proj hs k (emb h) ≠ 0 →
    ‖proj hs k (emb (hs k))‖ ^ 2 ≤ ‖proj hs k (emb h)‖ ^ 2

/-- `m_{k+1} = |π_k(h_{k+1})|²` (0-based `k`) -/
noncomputable def mm (hs : ℕ → Fin n → ℤ) (k : ℕ) : ℝ := ‖proj hs k (emb (hs k))‖ ^ 2

theorem proj_linear (hs : ℕ → Fin n → ℤ) (k : ℕ) (x y : E n) (a : ℝ) :
    proj hs k (x - a • y) = proj hs k x - a • proj hs k y := by
  simp [proj, map_sub, map_smul]

/-- **R+ along a flag.** For `k + 1 < n - 1`, with `g = π_k(h_{k+1})`, `μ = ⟪π_k h_{k+2}, g⟫ / |g|²`:
`m_{k+2} ≥ (1 − (μ − a)²) m_{k+1}` for every integer `a`. -/
theorem flag_rplus (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) (k : ℕ) (hk : k + 1 < n - 1)
    (hg : proj hs k (emb (hs k)) ≠ 0) (hp : proj hs (k + 1) (emb (hs (k + 1))) ≠ 0) (a : ℤ) :
    (1 - (⟪proj hs k (emb (hs (k + 1))), proj hs k (emb (hs k))⟫ / ‖proj hs k (emb (hs k))‖ ^ 2 - a) ^ 2) *
      mm hs k ≤ mm hs (k + 1) := by
  set g := proj hs k (emb (hs k))
  set μ := ⟪proj hs k (emb (hs (k + 1))), g⟫ / ‖g‖ ^ 2
  set p := proj hs (k + 1) (emb (hs (k + 1)))
  have hsplit : proj hs k (emb (hs (k + 1))) = p + μ • g := by
    have e : p = proj hs k (emb (hs (k + 1))) - μ • g := proj_succ hs k _ hg
    rw [e]; abel
  have horth : ⟪p, g⟫ = 0 := by
    have hgm : g ∈ Lsp hs (k + 1) := by
      have : g = emb (hs k) - (emb (hs k) - g) := by abel
      rw [this]
      refine Submodule.sub_mem _ (mem_Lsp_succ hs k) ?_
      rw [Lsp_succ]; exact Submodule.mem_sup_right (sub_proj_mem hs k _)
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal hgm (proj_mem hs (k + 1) _)
  have hflag : ∀ b : ℤ, ‖g‖ ^ 2 ≤ ‖p + (μ - b) • g‖ ^ 2 := by
    intro b
    have hmb := Lrel_sub_smul v (hs (k + 1)) (hs k) b (hF.mem _ hk) (hF.mem _ (by omega))
    have hprb : proj hs k (emb (hs (k + 1) - b • hs k)) = p + (μ - b) • g := by
      rw [emb_sub, emb_smul, proj_linear, hsplit, sub_smul]; abel
    have hneb : proj hs k (emb (hs (k + 1) - b • hs k)) ≠ 0 := by
      rw [hprb]
      intro h0
      have : p = -((μ - b) • g) := by rw [eq_neg_iff_add_eq_zero]; exact h0
      have hpp : ⟪p, p⟫ = 0 := by
        calc ⟪p, p⟫ = ⟪p, -((μ - b) • g)⟫ := by rw [← this]
          _ = 0 := by rw [inner_neg_right, inner_smul_right, horth]; ring
      exact hp (inner_self_eq_zero.1 hpp)
    have := hF.short k (by omega) _ hmb hneb
    rwa [hprb] at this
  exact rplus_geom g p μ horth hflag a

end Gen5.Flag
