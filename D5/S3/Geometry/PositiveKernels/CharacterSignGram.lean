/- GID: D5/S3/Geometry/PositiveKernels/CharacterSignGram
   generality: G
   mirror-B: D5/B/S3/Geometry/PositiveKernels/CharacterSignGram
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Classify zeros, separation, and signed finite Gram rank for character-sign kernels. -/

module

import OmegaBuild.Commands
public import D5.S3.Geometry.FixedCarrierGramRank.Upper
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Star.Real
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-!
A rational phase and sign give a rank-four Gram certificate on an additive group.
The signed diagonal form restricted to the sampled feature image determines both
positive semidefiniteness and rank.
The zero and separation criteria include both endpoints of the weight interval.
On a sample, subtraction is tested on active coefficients and sampled pairs.
A zero sampled column can carry any coefficient.
-/

compile_only_with_mathlib

set_option autoImplicit false

public section

namespace Omega.Geometry.FixedCarrierGramRank.CharacterGram

open scoped BigOperators Matrix

/-- The rational overlap of a phase and a sign, with the constant coordinate included. -/
@[expose] def kernel {G : Type*} [Sub G] {q : ℚ}
    (χ : G → unitary (Plane q)) (σ : G → ℚ) (w : ℚ) (x y : G) : ℚ :=
  (1 + w * (χ (x - y)).val.re + (1 - w) * σ (x - y)) / 2

/-- The constant, phase real part, phase imaginary part, and sign on the sample. -/
@[expose] def sampleFeatures {G ι : Type*} {q : ℚ}
    (χ : G → unitary (Plane q)) (σ : G → ℚ) (v : ι → G) (k : Fin 4) (i : ι) : ℝ :=
  ![1, (χ (v i)).val.re, (χ (v i)).val.im, σ (v i)] k

/-- Diagonal coefficients of the four sample features. -/
@[expose] noncomputable def featureWeights (q w : ℚ) : Fin 4 → ℝ :=
  ![1 / 2, (w : ℝ) / 2, (q : ℝ) * w / 2, (1 - (w : ℝ)) / 2]

/-- The unscaled feature columns of nonzero weight that are nonzero on the sample. -/
def activeFeatures {ι : Type*} (f : Fin 4 → ι → ℝ) (c : Fin 4 → ℝ) : Set (ι → ℝ) :=
  f '' {k | c k ≠ 0 ∧ f k ≠ 0}

section Mixture

variable {w a b : ℚ}

private theorem active_mul_nonneg (hw : 0 ≤ w) (ha : 0 < w → 0 ≤ a) : 0 ≤ w * a := by
  rcases hw.eq_or_lt with h | h
  · simp [← h]
  · exact mul_nonneg h.le (ha h)

private theorem active_mul_eq_zero (hw : 0 ≤ w) (ha : 0 < w → a = 0) : w * a = 0 := by
  rcases hw.eq_or_lt with h | h
  · simp [← h]
  · simp [ha h]

/-- Only the summands with positive weight contribute to the zero test. -/
private theorem mixture_eq_zero_iff (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (ha : 0 < w → 0 ≤ a) (hb : w < 1 → 0 ≤ b) :
    w * a + (1 - w) * b = 0 ↔ (0 < w → a = 0) ∧ (w < 1 → b = 0) := by
  have hA := active_mul_nonneg hw₀ ha
  have hB := active_mul_nonneg (sub_nonneg.mpr hw₁) (fun h => hb (sub_pos.mp h))
  constructor
  · intro h
    have hza : w * a = 0 := by linarith only [h, hA, hB]
    have hzb : (1 - w) * b = 0 := by linarith only [h, hA, hB]
    exact ⟨fun hw => (mul_eq_zero.mp hza).resolve_left hw.ne',
      fun hw => (mul_eq_zero.mp hzb).resolve_left (sub_pos.mpr hw).ne'⟩
  · rintro ⟨hA, hB⟩
    rw [active_mul_eq_zero hw₀ hA,
      active_mul_eq_zero (sub_nonneg.mpr hw₁) (fun h => hB (sub_pos.mp h)), add_zero]

/-- The unit test is the zero test applied to the deficits from one. -/
private theorem mixture_eq_one_iff (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (ha : 0 < w → a ≤ 1) (hb : w < 1 → b ≤ 1) :
    w * a + (1 - w) * b = 1 ↔ (0 < w → a = 1) ∧ (w < 1 → b = 1) := by
  have h :
      w * a + (1 - w) * b = 1 ↔ w * (1 - a) + (1 - w) * (1 - b) = 0 := by
    constructor <;> intro h <;> linarith only [h]
  rw [h, mixture_eq_zero_iff hw₀ hw₁ (fun hw => sub_nonneg.mpr (ha hw))
    (fun hw => sub_nonneg.mpr (hb hw))]
  simp only [sub_eq_zero, eq_comm (a := (1 : ℚ))]

end Mixture

section Subtraction

variable {G : Type*} [Sub G] {q w : ℚ}
variable {χ : G → unitary (Plane q)} {σ : G → ℚ}

private theorem kernel_eq_mixture (x y : G) :
    kernel χ σ w x y =
      w * ((1 + (χ (x - y)).val.re) / 2) + (1 - w) * ((1 + σ (x - y)) / 2) := by
  unfold kernel
  ring

/-- Zero requires minus one at the difference in each positively weighted reading. -/
theorem kernel_eq_zero_iff {G : Type*} [Sub G] {q w : ℚ}
    {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (x y : G)
    (hχ : 0 < w → -1 ≤ (χ (x - y)).val.re) (hσ : w < 1 → -1 ≤ σ (x - y)) :
    kernel χ σ w x y = 0 ↔
      (0 < w → (χ (x - y)).val.re = -1) ∧ (w < 1 → σ (x - y) = -1) := by
  rw [kernel_eq_mixture, mixture_eq_zero_iff hw₀ hw₁
    (fun hw => by linarith only [hχ hw]) (fun hw => by linarith only [hσ hw])]
  have reading (t : ℚ) : (1 + t) / 2 = 0 ↔ t = -1 := by
    constructor <;> intro h <;> linarith only [h]
  simp only [reading]

/-- Pointwise upper bounds on the active readings suffice for the unit level set. -/
private theorem kernel_eq_one_iff (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (x y : G)
    (hχ : 0 < w → (χ (x - y)).val.re ≤ 1) (hσ : w < 1 → σ (x - y) ≤ 1) :
    kernel χ σ w x y = 1 ↔
      (0 < w → (χ (x - y)).val.re = 1) ∧ (w < 1 → σ (x - y) = 1) := by
  rw [kernel_eq_mixture, mixture_eq_one_iff hw₀ hw₁
    (fun hw => by linarith only [hχ hw]) (fun hw => by linarith only [hσ hw])]
  have reading (t : ℚ) : (1 + t) / 2 = 1 ↔ t = 1 := by
    constructor <;> intro h <;> linarith only [h]
  simp only [reading]

private theorem kernel_apply (x y : G)
    (hχ : w ≠ 0 → (χ (x - y)).val.re = (χ x / χ y).val.re)
    (hσ : w ≠ 1 → σ (x - y) = σ x * σ y) :
    kernel χ σ w x y =
      (1 + w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
        (1 - w) * (σ x * σ y)) / 2 := by
  unfold kernel
  have hp : w * (χ (x - y)).val.re =
      w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) := by
    by_cases hw : w = 0
    · simp [hw]
    · rw [hχ hw, plane_re_div]
  have hs : (1 - w) * σ (x - y) = (1 - w) * (σ x * σ y) := by
    by_cases hw : w = 1
    · simp [hw]
    · rw [hσ hw]
  rw [hp, hs]

/-- The four entries of the weighted diagonal give the kernel on each sample pair. -/
private theorem kernel_factor {ι : Type*} (v : ι → G)
    (hχ : w ≠ 0 → ∀ i j, (χ (v i - v j)).val.re = (χ (v i) / χ (v j)).val.re)
    (hσ : w ≠ 1 → ∀ i j, σ (v i - v j) = σ (v i) * σ (v j)) :
    let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
    (Matrix.of fun i j => (kernel χ σ w (v i) (v j) : ℝ)) =
      F * Matrix.diagonal (featureWeights q w) * Fᵀ := by
  dsimp only
  ext i j
  rw [Matrix.of_apply, kernel_apply (v i) (v j) (fun hw => hχ hw i j)
    (fun hw => hσ hw i j), Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, sampleFeatures, featureWeights,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  push_cast
  ring

private theorem diagonal_eq_sqrt_gram {ι : Type*} (f : Fin 4 → ι → ℝ) (c : Fin 4 → ℝ)
    (hc : ∀ k, f k ≠ 0 → 0 ≤ c k) :
    let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => f k i
    let B : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => Real.sqrt (c k) * f k i
    F * Matrix.diagonal c * Fᵀ = B * Bᵀ := by
  dsimp only
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hf : f k = 0
  · simp [hf]
  · rw [mul_mul_mul_comm (Real.sqrt (c k)), Real.mul_self_sqrt (hc k hf)]
    ring

private theorem active_span {ι : Type*} (f : Fin 4 → ι → ℝ) (c : Fin 4 → ℝ)
    (hc : ∀ k, f k ≠ 0 → 0 ≤ c k) :
    Submodule.span ℝ (Set.range fun k => Real.sqrt (c k) • f k) =
      Submodule.span ℝ (activeFeatures f c) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    by_cases hk : c k = 0
    · simp [hk]
    by_cases hf : f k = 0
    · simp [hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, ⟨hk, hf⟩, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, ⟨hk, hf⟩, rfl⟩
    have hs : Real.sqrt (c k) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (hc k hf) hk.symm)).ne'
    have hspan : Submodule.span ℝ {Real.sqrt (c k) • f k} ≤
        Submodule.span ℝ (Set.range fun j => Real.sqrt (c j) • f j) :=
      Submodule.span_mono (by simp)
    rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hs)] at hspan
    exact hspan (Submodule.mem_span_singleton_self _)

section SignedForm

variable {ι : Type*} [Fintype ι]

private theorem sampled_pairing (A : Matrix ι (Fin 4) ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (x : ι → ℝ) (y : Fin 4 → ℝ) :
    C.toBilin' (Aᵀ *ᵥ x) y = x ⬝ᵥ ((A * C) *ᵥ y) := by
  rw [Matrix.toBilin'_apply', dotProduct_comm (Aᵀ *ᵥ x),
    Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]

/-- Rank equals image dimension minus the dimension of the restricted right radical. -/
private theorem rank_eq_finrank_image_sub_radical
    (A : Matrix ι (Fin 4) ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) :
    let U := LinearMap.range Aᵀ.mulVecLin
    let R := LinearMap.ker ((C.toBilin'.restrict U).flip)
    (A * C * Aᵀ).rank = Module.finrank ℝ U - Module.finrank ℝ R := by
  let T := Aᵀ.mulVecLin
  let U := LinearMap.range T
  let L := (A * C).mulVecLin.domRestrict U
  have hrange : LinearMap.range (A * C * Aᵀ).mulVecLin = LinearMap.range L := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact (LinearMap.range_domRestrict _ _).symm
  have hker : LinearMap.ker L = LinearMap.ker ((C.toBilin'.restrict U).flip) := by
    ext y
    simp only [LinearMap.mem_ker]
    constructor
    · intro hy
      ext z
      obtain ⟨x, hx⟩ := z.property
      change C.toBilin' (z : Fin 4 → ℝ) (y : Fin 4 → ℝ) = 0
      rw [← hx]
      change C.toBilin' (Aᵀ *ᵥ x) (y : Fin 4 → ℝ) = 0
      rw [sampled_pairing A C]
      change x ⬝ᵥ L y = 0
      rw [hy, dotProduct_zero]
    · intro hy
      apply dotProduct_eq_zero
      intro x
      rw [dotProduct_comm]
      have hp := LinearMap.congr_fun hy (T.rangeRestrict x)
      change C.toBilin' (Aᵀ *ᵥ x) (y : Fin 4 → ℝ) = 0 at hp
      exact (sampled_pairing A C x y).symm ▸ hp
  have hdim := L.finrank_range_add_finrank_ker
  rw [← hrange, ← Matrix.rank, hker] at hdim
  exact Nat.eq_sub_of_add_eq hdim

/-- A real signed diagonal Gram matrix is PSD exactly when the diagonal quadratic form is
nonnegative on the sampled image. -/
private theorem diagonal_posSemidef_iff (A : Matrix ι (Fin 4) ℝ) (c : Fin 4 → ℝ) :
    (A * Matrix.diagonal c * Aᵀ).PosSemidef ↔
      ∀ y : LinearMap.range Aᵀ.mulVecLin, 0 ≤ y.val ⬝ᵥ (Matrix.diagonal c *ᵥ y.val) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hs : (A * Matrix.diagonal c * Aᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hquad (x : ι → ℝ) :
      star x ⬝ᵥ ((A * Matrix.diagonal c * Aᵀ) *ᵥ x) =
        (Aᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal c *ᵥ (Aᵀ *ᵥ x)) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, ← sampled_pairing, Matrix.toBilin'_apply']
  constructor
  · rintro ⟨_, h⟩ ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hy
    exact hquad x ▸ h x
  · intro h
    refine ⟨hs, fun x => ?_⟩
    rw [hquad]
    exact h (Aᵀ.mulVecLin.rangeRestrict x)

end SignedForm

/-- Exact sample rank is the dimension of the feature image less its restricted radical.
With nonnegative weights on nonzero columns it is the dimension of the active column span. -/
theorem rank_eq_finrank_activeFeatures {G ι : Type*} [Sub G] [Fintype ι]
    {q w : ℚ} {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (v : ι → G)
    (hχ : w ≠ 0 → ∀ i j, (χ (v i - v j)).val.re = (χ (v i) / χ (v j)).val.re)
    (hσ : w ≠ 1 → ∀ i j, σ (v i - v j) = σ (v i) * σ (v j)) :
    let M := Matrix.of fun i j => (kernel χ σ w (v i) (v j) : ℝ)
    let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
    let D := Matrix.diagonal (featureWeights q w)
    let U := LinearMap.range Fᵀ.mulVecLin
    let R := LinearMap.ker ((D.toBilin'.restrict U).flip)
    M.rank = Module.finrank ℝ U - Module.finrank ℝ R ∧
      ((∀ k, sampleFeatures χ σ v k ≠ 0 → 0 ≤ featureWeights q w k) →
        M.rank = Module.finrank ℝ
          (Submodule.span ℝ (activeFeatures (sampleFeatures χ σ v) (featureWeights q w)))) := by
  dsimp only
  rw [kernel_factor v hχ hσ]
  refine ⟨rank_eq_finrank_image_sub_radical _ _, fun hc => ?_⟩
  rw [diagonal_eq_sqrt_gram _ _ hc, Matrix.rank_self_mul_transpose,
    Matrix.rank_eq_finrank_span_cols]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range fun k =>
    Real.sqrt (featureWeights q w k) • sampleFeatures χ σ v k)) = _
  rw [active_span _ _ hc]

/-- Every sample has rank at most four. Its diagonal form is nonnegative on the realized
feature image exactly when the kernel matrix is PSD. -/
theorem kernel_gram {G ι : Type*} [Sub G] [Fintype ι]
    {q w : ℚ} {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (v : ι → G)
    (hχ : w ≠ 0 → ∀ i j, (χ (v i - v j)).val.re = (χ (v i) / χ (v j)).val.re)
    (hσ : w ≠ 1 → ∀ i j, σ (v i - v j) = σ (v i) * σ (v j)) :
    let M := Matrix.of fun i j => (kernel χ σ w (v i) (v j) : ℝ)
    let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
    let D := Matrix.diagonal (featureWeights q w)
    let U := LinearMap.range Fᵀ.mulVecLin
    M.rank ≤ 4 ∧
      (M.PosSemidef ↔ ∀ y : U, 0 ≤ y.val ⬝ᵥ (D *ᵥ y.val)) ∧
      ((∀ k, sampleFeatures χ σ v k ≠ 0 → 0 ≤ featureWeights q w k) → M.PosSemidef) := by
  dsimp only
  rw [kernel_factor v hχ hσ]
  refine ⟨?_, diagonal_posSemidef_iff _ _, fun hc => ?_⟩
  · let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
    let D := Matrix.diagonal (featureWeights q w)
    simpa only [Fintype.card_fin] using (Matrix.rank_mul_le_left (F * D) Fᵀ).trans
      ((Matrix.rank_mul_le_left F D).trans (Matrix.rank_le_card_width F))
  · rw [diagonal_eq_sqrt_gram _ _ hc]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose
        (Matrix.of fun i k => Real.sqrt (featureWeights q w k) * sampleFeatures χ σ v k i)

end Subtraction

variable {G : Type*} [AddGroup G] {q w : ℚ}
variable {χ : G → unitary (Plane q)} {σ : G → ℚ}

private theorem sign_bound_of_normalized (hσ : ∀ x y, σ (x - y) = σ x * σ y)
    (hσ₀ : σ 0 = 1) (g : G) : |σ g| ≤ 1 := by
  have hsq : σ g ^ 2 = 1 := by simpa only [sub_self, hσ₀, pow_two] using (hσ g g).symm
  rw [abs_le]
  constructor <;> nlinarith only [hsq]

/-- With active subtraction laws, the only remaining tests are sign normalization and separation
by the active readings. A singular phase parameter is allowed via its real part. -/
theorem isGramKernel_iff {G : Type*} [AddGroup G] {q w : ℚ}
    {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hq : 0 < w → ∀ g, (χ g).val.im ≠ 0 → 0 ≤ q)
    (hχ : 0 < w → ∀ x y, (χ (x - y)).val.re = (χ x / χ y).val.re)
    (hσ : w < 1 → ∀ x y, σ (x - y) = σ x * σ y) :
    IsGramKernel 4 (kernel χ σ w) ↔
      (w < 1 → σ 0 = 1) ∧
      ∀ g, (0 < w → (χ g).val.re = 1) → (w < 1 → σ g = 1) → g = 0 := by
  have hphase₀ (hw : 0 < w) : (χ 0).val.re = 1 := by
    simpa [QuadraticAlgebra.re_one] using hχ hw 0 0
  have hdiag : kernel χ σ w 0 0 = 1 ↔ (w < 1 → σ 0 = 1) := by
    have hp : w * ((χ 0).val.re - 1) = 0 :=
      active_mul_eq_zero hw₀ (fun hw => by rw [hphase₀ hw, sub_self])
    have hdiag' : kernel χ σ w 0 0 = 1 ↔ (1 - w) * (σ 0 - 1) = 0 := by
      simp only [kernel, sub_self]
      constructor <;> intro h <;> linarith only [h, hp]
    rw [hdiag']
    constructor
    · intro h hs
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_pos.mpr hs).ne')
    · intro h
      exact active_mul_eq_zero (sub_nonneg.mpr hw₁) (fun hs => sub_eq_zero.mpr (h (sub_pos.mp hs)))
  have hphaseBounds (hw : 0 < w) (g : G) : |(χ g).val.re| ≤ 1 := by
    by_cases him : (χ g).val.im = 0
    · have hn : (χ g).val.re ^ 2 = 1 := by simpa [him] using plane_norm (χ g)
      rw [abs_le]
      constructor <;> nlinarith only [hn]
    · exact plane_re_bound (hq hw g him) (χ g)
  have hlevels (hσ₀ : w < 1 → σ 0 = 1) (x y : G) :
      kernel χ σ w x y = 1 ↔
        (0 < w → (χ (x - y)).val.re = 1) ∧ (w < 1 → σ (x - y) = 1) :=
    kernel_eq_one_iff hw₀ hw₁ x y
      (fun hw => (abs_le.mp (hphaseBounds hw (x - y))).2)
      (fun hs => (abs_le.mp (sign_bound_of_normalized (hσ hs) (hσ₀ hs) (x - y))).2)
  have hgram {ι : Type} [Fintype ι] (v : ι → G) :=
    kernel_gram v
      (fun hw i j => hχ (lt_of_le_of_ne hw₀ hw.symm) (v i) (v j))
      (fun hw i j => hσ (lt_of_le_of_ne hw₁ hw) (v i) (v j))
  have hweights {ι : Type} (v : ι → G)
      (k : Fin 4) (hf : sampleFeatures χ σ v k ≠ 0) : 0 ≤ featureWeights q w k := by
    have hwR : 0 ≤ (w : ℝ) := by exact_mod_cast hw₀
    have hsR : 0 ≤ 1 - (w : ℝ) := by exact_mod_cast sub_nonneg.mpr hw₁
    fin_cases k
    · norm_num [featureWeights]
    · simp [featureWeights]
      positivity
    · have hqw : 0 ≤ q * w := by
        rcases hw₀.eq_or_lt with hz | hw
        · simp [← hz]
        · have him : ∃ i, (χ (v i)).val.im ≠ 0 := by
            by_contra! hall
            exact hf (by funext i; simp [sampleFeatures, Matrix.cons_val, hall])
          obtain ⟨i, hi⟩ := him
          exact mul_nonneg (hq hw (v i) hi) hw.le
      have hqwR : 0 ≤ (q : ℝ) * (w : ℝ) := by exact_mod_cast hqw
      simp [featureWeights]
      positivity
    · simp [featureWeights]
      positivity
  constructor
  · intro hK
    have hσ₀ := hdiag.mp (hK.normalized 0)
    refine ⟨hσ₀, fun g hphase hsign => hK.separates g 0 ((hlevels hσ₀ g 0).mpr ?_)⟩
    simpa only [sub_zero] using And.intro hphase hsign
  · rintro ⟨hσ₀, hseparates⟩
    refine {
      symmetric := ?_
      translate := fun x y a => by simp only [kernel, add_sub_add_right_eq_sub]
      normalized := fun x => by simpa only [kernel, sub_self] using hdiag.mpr hσ₀
      bounds := ?_
      separates := fun x y h => ?_
      psd := fun _ v => (hgram v).2.2 (hweights v)
      rank := fun _ v => (hgram v).1 }
    · intro x y
      have happly (x y : G) := kernel_apply x y
        (fun hw => hχ (lt_of_le_of_ne hw₀ hw.symm) x y)
        (fun hw => hσ (lt_of_le_of_ne hw₁ hw) x y)
      rw [happly x y, happly y x]
      ring
    · intro x y
      have hχb (hw : 0 < w) := abs_le.mp (hphaseBounds hw (x - y))
      have hσb (hs : w < 1) := abs_le.mp (sign_bound_of_normalized (hσ hs) (hσ₀ hs) (x - y))
      have hsw := sub_nonneg.mpr hw₁
      have hpl := active_mul_nonneg hw₀ (fun hw => sub_nonneg.mpr (hχb hw).1)
      have hpu := active_mul_nonneg hw₀ (fun hw => sub_nonneg.mpr (hχb hw).2)
      have hsl := active_mul_nonneg hsw (fun hs => sub_nonneg.mpr (hσb (sub_pos.mp hs)).1)
      have hsu := active_mul_nonneg hsw (fun hs => sub_nonneg.mpr (hσb (sub_pos.mp hs)).2)
      unfold kernel
      constructor
      · linarith only [hpl, hsl]
      · linarith only [hpu, hsu]
    · obtain ⟨hphase, hsign⟩ := (hlevels hσ₀ x y).mp h
      exact sub_eq_zero.mp (hseparates (x - y) hphase hsign)

end Omega.Geometry.FixedCarrierGramRank.CharacterGram
