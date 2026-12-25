import LRSpectrumFull.Sext6.Gen5.Alive

/-!
# Gen5: signed permutations map flags to flags (generic `n`)   (2026-12-10)

`SP n`: a permutation `σ` and signs `s i = ±1`, acting by `(g • x) i = s i * x (σ i)`.
Proved: the action preserves dot products, relations, `emb`-inner products, the spans `Lsp`, the projections, `mm`;
`flag_act : IsFlag v hs → IsFlag (g • v) (g • hs ·)`; and distance-to-ℤ data (`dZ`) of `t·v` up to reindexing.
-/

namespace Gen5.Flag

open RealInnerProductSpace

variable {n : ℕ}

structure SP (n : ℕ) where
  σ : Equiv.Perm (Fin n)
  s : Fin n → ℤ
  hs : ∀ i, s i * s i = 1

namespace SP

def act (g : SP n) (x : Fin n → ℤ) : Fin n → ℤ := fun i => g.s i * x (g.σ i)

/-- inverse action -/
def inv (g : SP n) (x : Fin n → ℤ) : Fin n → ℤ := fun j => g.s (g.σ.symm j) * x (g.σ.symm j)

theorem act_inv (g : SP n) (x : Fin n → ℤ) : g.act (g.inv x) = x := by
  funext i; simp only [act, inv, Equiv.symm_apply_apply, ← mul_assoc, g.hs, one_mul]

theorem sR (g : SP n) (i : Fin n) : (g.s i : ℝ) * g.s i = 1 := by exact_mod_cast g.hs i

theorem dot_act (g : SP n) (x y : Fin n → ℤ) : ∑ i, g.act x i * g.act y i = ∑ i, x i * y i := by
  have : ∀ i, g.act x i * g.act y i = x (g.σ i) * y (g.σ i) := by
    intro i; simp only [act]
    calc g.s i * x (g.σ i) * (g.s i * y (g.σ i)) = (g.s i * g.s i) * (x (g.σ i) * y (g.σ i)) := by ring
      _ = _ := by rw [g.hs, one_mul]
  simp only [this]
  exact Equiv.sum_comp g.σ (fun j => x j * y j)

theorem act_add (g : SP n) (x y : Fin n → ℤ) : g.act (x + y) = g.act x + g.act y := by
  funext i; simp [act, mul_add]

theorem act_smul (g : SP n) (a : ℤ) (x : Fin n → ℤ) : g.act (a • x) = a • g.act x := by
  funext i; simp [act]; ring

theorem act_sum {ι : Type*} (g : SP n) (s : Finset ι) (f : ι → Fin n → ℤ) :
    g.act (∑ i ∈ s, f i) = ∑ i ∈ s, g.act (f i) := by
  funext j; simp [act, Finset.sum_apply, Finset.mul_sum]

/-- the real linear map -/
def L (g : SP n) : E n →ₗ[ℝ] E n where
  toFun x := WithLp.toLp 2 (fun i => (g.s i : ℝ) * x (g.σ i))
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp; ring

theorem L_apply (g : SP n) (x : E n) (i : Fin n) : g.L x i = (g.s i : ℝ) * x (g.σ i) := rfl

theorem inner_L (g : SP n) (x y : E n) : ⟪g.L x, g.L y⟫ = ⟪x, y⟫ := by
  simp only [PiLp.inner_apply, L_apply, RCLike.inner_apply, conj_trivial]
  have : ∀ i, (g.s i : ℝ) * y (g.σ i) * ((g.s i : ℝ) * x (g.σ i)) = y (g.σ i) * x (g.σ i) := by
    intro i
    calc (g.s i : ℝ) * y (g.σ i) * ((g.s i : ℝ) * x (g.σ i)) = ((g.s i : ℝ) * g.s i) * (y (g.σ i) * x (g.σ i)) := by ring
      _ = _ := by rw [g.sR, one_mul]
  simp only [this]
  exact Equiv.sum_comp g.σ (fun j => y j * x j)

theorem norm_L (g : SP n) (x : E n) : ‖g.L x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℝ), norm_eq_sqrt_re_inner (𝕜 := ℝ), inner_L]

theorem L_emb (g : SP n) (h : Fin n → ℤ) : g.L (emb h) = emb (g.act h) := by
  ext i; simp [L_apply, emb, act]

theorem L_injective (g : SP n) : Function.Injective g.L := by
  intro x y hxy
  have : ‖g.L (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
  rw [norm_L, norm_eq_zero] at this
  exact sub_eq_zero.1 this

end SP

theorem Lsp_act (g : SP n) (hs : ℕ → Fin n → ℤ) (k : ℕ) :
    Lsp (fun i => g.act (hs i)) k = (Lsp hs k).map g.L := by
  simp only [Lsp, Submodule.map_span]
  congr 1
  ext x; simp [SP.L_emb]

theorem mem_Lsp_act_iff (g : SP n) (hs : ℕ → Fin n → ℤ) (k : ℕ) (x : E n) :
    g.L x ∈ Lsp (fun i => g.act (hs i)) k ↔ x ∈ Lsp hs k := by
  rw [Lsp_act]
  constructor
  · rintro ⟨w, hw, hwx⟩
    rwa [g.L_injective hwx] at hw
  · intro hx; exact Submodule.mem_map_of_mem hx

theorem proj_act (g : SP n) (hs : ℕ → Fin n → ℤ) (k : ℕ) (x : E n) :
    proj (fun i => g.act (hs i)) k (g.L x) = g.L (proj hs k x) := by
  show (Lsp _ k)ᗮ.starProjection (g.L x) = g.L (proj hs k x)
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Lsp_act] at hu
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hu
    rw [SP.inner_L]
    exact Submodule.inner_right_of_mem_orthogonal hw (proj_mem hs k x)
  · rw [Submodule.orthogonal_orthogonal, ← map_sub, mem_Lsp_act_iff]
    exact sub_proj_mem hs k x

theorem mm_act (g : SP n) (hs : ℕ → Fin n → ℤ) (k : ℕ) : mm (fun i => g.act (hs i)) k = mm hs k := by
  simp only [mm]
  rw [← SP.L_emb, proj_act, SP.norm_L]

theorem flag_act (g : SP n) (v : Fin n → ℤ) (hs : ℕ → Fin n → ℤ) (hF : IsFlag v hs) :
    IsFlag (g.act v) (fun i => g.act (hs i)) := by
  refine ⟨fun i hi => ?_, ?_, fun h hh => ?_, fun k hk h hh hp => ?_⟩
  · have := hF.mem i hi
    simp only [Lrel, Set.mem_setOf_eq] at this ⊢
    rw [g.dot_act]; exact this
  · have := hF.indep.map' g.L (LinearMap.ker_eq_bot.2 g.L_injective)
    simpa [Function.comp_def, SP.L_emb] using this
  · have hh' : g.inv h ∈ Lrel v := by
      simp only [Lrel, Set.mem_setOf_eq] at hh ⊢
      rw [← g.dot_act, g.act_inv]; exact hh
    obtain ⟨c, hc⟩ := hF.span _ hh'
    refine ⟨c, ?_⟩
    rw [← g.act_inv h, hc, SP.act_sum]
    exact Finset.sum_congr rfl fun x _ => by funext i; simp [SP.act]; ring
  · have hh' : g.inv h ∈ Lrel v := by
      simp only [Lrel, Set.mem_setOf_eq] at hh ⊢
      rw [← g.dot_act, g.act_inv]; exact hh
    rw [← g.act_inv h, ← SP.L_emb, proj_act] at hp ⊢
    rw [← SP.L_emb, proj_act, SP.norm_L, SP.norm_L]
    have hp' : proj hs k (emb (g.inv h)) ≠ 0 := by
      intro h0; apply hp; rw [h0, map_zero]
    exact hF.short k hk _ hh' hp'

/-! ### loneliness under signed permutations -/

theorem dZ_neg (a : ℝ) : dZ (-a) = dZ a := by
  unfold dZ
  by_cases h : Int.fract a = 0
  · rw [Int.fract_neg_eq_zero.2 h, h]
  · rw [Int.fract_neg h]; rw [min_comm]; ring_nf

theorem lonely_act (g : SP n) (v : Fin n → ℤ) (θ : ℝ) :
    (∃ t : ℝ, ∀ j, θ ≤ dZ ((g.act v j : ℝ) * t)) ↔ ∃ t : ℝ, ∀ j, θ ≤ dZ ((v j : ℝ) * t) := by
  have key : ∀ t j, dZ ((g.act v j : ℝ) * t) = dZ ((v (g.σ j) : ℝ) * t) := by
    intro t j
    simp only [SP.act, Int.cast_mul]
    rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.1 (g.hs j)) with ⟨h1, -⟩ | ⟨h1, -⟩
    · simp [h1]
    · simp only [h1, Int.cast_neg, Int.cast_one, neg_mul, one_mul, dZ_neg]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun j => ?_⟩
    have := ht (g.σ.symm j); rw [key, Equiv.apply_symm_apply] at this; exact this
  · rintro ⟨t, ht⟩
    exact ⟨t, fun j => by rw [key]; exact ht _⟩

end Gen5.Flag
