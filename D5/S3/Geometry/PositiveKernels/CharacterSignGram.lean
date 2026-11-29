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
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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
The zero criterion excludes exact cancellation between nonzero signed contributions.
Its positive-weight corollary and the separation theorem include both endpoints.
One weighted subtraction law is tested only on the pairs used by each theorem.
A zero sampled column can carry any coefficient. On the whole carrier, signed
coefficients are governed by positivity on the actual feature span and by
separation through weighted feature distance.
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

end Mixture

section Subtraction

variable {G : Type*} [Sub G] {q w : ℚ}
variable {χ : G → unitary (Plane q)} {σ : G → ℚ}

/-- At a zero each active reading equals minus one if the two weighted terms have
nonnegative product or unequal squared magnitudes. These conditions exclude precisely
the nonzero pairs of opposite terms. -/
theorem kernel_eq_zero_iff {G : Type*} [Sub G] {q w : ℚ}
    {χ : G → unitary (Plane q)} {σ : G → ℚ} (x y : G)
    (hcancel : let A := w * (1 + (χ (x - y)).val.re)
               let B := (1 - w) * (1 + σ (x - y))
               0 ≤ A * B ∨ A ^ 2 ≠ B ^ 2) :
    kernel χ σ w x y = 0 ↔
      (w ≠ 0 → (χ (x - y)).val.re = -1) ∧ (w ≠ 1 → σ (x - y) = -1) := by
  let A := w * (1 + (χ (x - y)).val.re)
  let B := (1 - w) * (1 + σ (x - y))
  have hsum : 2 * kernel χ σ w x y = A + B := by
    dsimp [kernel, A, B]
    ring
  change 0 ≤ A * B ∨ A ^ 2 ≠ B ^ 2 at hcancel
  constructor
  · intro hK
    have hs : A + B = 0 := by rw [hK] at hsum; linarith only [hsum]
    have hBA : B = -A := by linarith only [hs]
    have hproduct : 0 ≤ A * B := hcancel.resolve_right (by simp [hBA])
    rw [hBA] at hproduct
    have hA : A = 0 := by
      have hAA : A * A = 0 := by nlinarith only [hproduct, sq_nonneg A]
      exact (mul_eq_zero.mp hAA).elim id id
    have hB : B = 0 := by linarith only [hs, hA]
    change w * (1 + (χ (x - y)).val.re) = 0 at hA
    change (1 - w) * (1 + σ (x - y)) = 0 at hB
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · have ha := (mul_eq_zero.mp hA).resolve_left hw
      linarith only [ha]
    · have hc : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
      have hb := (mul_eq_zero.mp hB).resolve_left hc
      linarith only [hb]
  · rintro ⟨ha, hb⟩
    have hA : A = 0 := by
      by_cases hw : w = 0
      · simp [A, hw]
      · simp [A, ha hw]
    have hB : B = 0 := by
      by_cases hw : w = 1
      · simp [B, hw]
      · simp [B, hb hw]
    linarith only [hsum, hA, hB]

/-- The original positive-weight zero criterion follows from the product condition. -/
theorem kernel_eq_zero_iff_of_active_bounds {G : Type*} [Sub G] {q w : ℚ}
    {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (x y : G)
    (hχ : 0 < w → -1 ≤ (χ (x - y)).val.re) (hσ : w < 1 → -1 ≤ σ (x - y)) :
    kernel χ σ w x y = 0 ↔
      (0 < w → (χ (x - y)).val.re = -1) ∧ (w < 1 → σ (x - y) = -1) := by
  have hA : 0 ≤ w * (1 + (χ (x - y)).val.re) :=
    active_mul_nonneg hw₀ (fun hw => by linarith only [hχ hw])
  have hB : 0 ≤ (1 - w) * (1 + σ (x - y)) :=
    active_mul_nonneg (sub_nonneg.mpr hw₁)
      (fun hw => by linarith only [hσ (sub_pos.mp hw)])
  rw [kernel_eq_zero_iff x y (Or.inl (mul_nonneg hA hB))]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨fun hw => ha hw.ne', fun hw => hb (ne_of_lt hw)⟩
  · rintro ⟨ha, hb⟩
    exact ⟨fun hw => ha (lt_of_le_of_ne hw₀ hw.symm),
      fun hw => hb (lt_of_le_of_ne hw₁ hw)⟩

/-- The unit level set uses the public zero theorem on the negated readings. -/
private theorem kernel_eq_one_iff (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (x y : G)
    (hχ : 0 < w → (χ (x - y)).val.re ≤ 1) (hσ : w < 1 → σ (x - y) ≤ 1) :
    kernel χ σ w x y = 1 ↔
      (0 < w → (χ (x - y)).val.re = 1) ∧ (w < 1 → σ (x - y) = 1) := by
  have hA : 0 ≤ w * (1 + (-χ (x - y)).val.re) := by
    apply active_mul_nonneg hw₀
    intro hw
    change 0 ≤ 1 + -(χ (x - y)).val.re
    linarith only [hχ hw]
  have hB : 0 ≤ (1 - w) * (1 + -σ (x - y)) := by
    apply active_mul_nonneg (sub_nonneg.mpr hw₁)
    intro hw
    linarith only [hσ (sub_pos.mp hw)]
  have hz := kernel_eq_zero_iff (χ := fun g => -χ g)
    (σ := fun g => -σ g) (w := w) x y (Or.inl (mul_nonneg hA hB))
  have hcomp : kernel (fun g => -χ g) (fun g => -σ g) w x y =
      1 - kernel χ σ w x y := by
    unfold kernel
    change (1 + w * -(χ (x - y)).val.re + (1 - w) * -σ (x - y)) / 2 =
      1 - (1 + w * (χ (x - y)).val.re + (1 - w) * σ (x - y)) / 2
    ring
  constructor
  · intro h
    have hn : kernel (fun g => -χ g) (fun g => -σ g) w x y = 0 := by
      rw [hcomp, h]
      norm_num
    obtain ⟨hp, hs⟩ := hz.mp hn
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · have ht := hp hw.ne'
      change -(χ (x - y)).val.re = -1 at ht
      linarith only [ht]
    · have ht := hs (ne_of_lt hw)
      change -σ (x - y) = -1 at ht
      linarith only [ht]
  · rintro ⟨hp, hs⟩
    have hn : kernel (fun g => -χ g) (fun g => -σ g) w x y = 0 := by
      apply hz.mpr
      refine ⟨fun hw => ?_, fun hw => ?_⟩
      · change -(χ (x - y)).val.re = -1
        rw [hp (lt_of_le_of_ne hw₀ hw.symm)]
      · rw [hs (lt_of_le_of_ne hw₁ hw)]
    rw [hcomp] at hn
    linarith only [hn]

private theorem weighted_subtraction_of_subtraction (x y : G)
    (hχ : w ≠ 0 → (χ (x - y)).val.re = (χ x / χ y).val.re)
    (hσ : w ≠ 1 → σ (x - y) = σ x * σ y) :
    w * (χ (x - y)).val.re + (1 - w) * σ (x - y) =
      w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
        (1 - w) * (σ x * σ y) := by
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

private theorem kernel_apply (x y : G)
    (H : w * (χ (x - y)).val.re + (1 - w) * σ (x - y) =
      w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
        (1 - w) * (σ x * σ y)) :
    kernel χ σ w x y =
      (1 + w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
        (1 - w) * (σ x * σ y)) / 2 := by
  unfold kernel
  linarith only [H]

/-- The single weighted subtraction law gives the four-feature factorization. -/
private theorem kernel_factor {ι : Type*} (v : ι → G)
    (H : ∀ i j,
      w * (χ (v i - v j)).val.re + (1 - w) * σ (v i - v j) =
        w * ((χ (v i)).val.re * (χ (v j)).val.re +
          q * (χ (v i)).val.im * (χ (v j)).val.im) +
        (1 - w) * (σ (v i) * σ (v j))) :
    let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
    (Matrix.of fun i j => (kernel χ σ w (v i) (v j) : ℝ)) =
      F * Matrix.diagonal (featureWeights q w) * Fᵀ := by
  dsimp only
  ext i j
  rw [Matrix.of_apply, kernel_apply (v i) (v j) (H i j), Matrix.mul_apply]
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
    (H : ∀ i j,
      w * (χ (v i - v j)).val.re + (1 - w) * σ (v i - v j) =
        w * ((χ (v i)).val.re * (χ (v j)).val.re +
          q * (χ (v i)).val.im * (χ (v j)).val.im) +
        (1 - w) * (σ (v i) * σ (v j))) :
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
  rw [kernel_factor v H]
  refine ⟨rank_eq_finrank_image_sub_radical _ _, fun hc => ?_⟩
  rw [diagonal_eq_sqrt_gram _ _ hc, Matrix.rank_self_mul_transpose,
    Matrix.rank_eq_finrank_span_cols]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range fun k =>
    Real.sqrt (featureWeights q w k) • sampleFeatures χ σ v k)) = _
  rw [active_span _ _ hc]

/-- The sample rank is at most the rank of the four-coordinate diagonal weight matrix.
Its diagonal form is nonnegative on the realized
feature image exactly when the kernel matrix is PSD. -/
theorem kernel_gram {G ι : Type*} [Sub G] [Fintype ι]
    {q w : ℚ} {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (v : ι → G)
    (H : ∀ i j,
      w * (χ (v i - v j)).val.re + (1 - w) * σ (v i - v j) =
        w * ((χ (v i)).val.re * (χ (v j)).val.re +
          q * (χ (v i)).val.im * (χ (v j)).val.im) +
        (1 - w) * (σ (v i) * σ (v j))) :
    let M := Matrix.of fun i j => (kernel χ σ w (v i) (v j) : ℝ)
    let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
    let D := Matrix.diagonal (featureWeights q w)
    let U := LinearMap.range Fᵀ.mulVecLin
    M.rank ≤ D.rank ∧
      (M.PosSemidef ↔ ∀ y : U, 0 ≤ y.val ⬝ᵥ (D *ᵥ y.val)) ∧
      ((∀ k, sampleFeatures χ σ v k ≠ 0 → 0 ≤ featureWeights q w k) → M.PosSemidef) := by
  dsimp only
  rw [kernel_factor v H]
  refine ⟨?_, diagonal_posSemidef_iff _ _, fun hc => ?_⟩
  · let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
    let D := Matrix.diagonal (featureWeights q w)
    exact (Matrix.rank_mul_le_left (F * D) Fᵀ).trans (Matrix.rank_mul_le_right F D)
  · rw [diagonal_eq_sqrt_gram _ _ hc]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose
        (Matrix.of fun i k => Real.sqrt (featureWeights q w k) * sampleFeatures χ σ v k i)

/-- The separate active subtraction laws imply the weighted rank theorem. -/
theorem rank_eq_finrank_activeFeatures_of_subtraction {G ι : Type*} [Sub G] [Fintype ι]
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
  exact rank_eq_finrank_activeFeatures v (fun i j =>
    weighted_subtraction_of_subtraction (v i) (v j)
      (fun hw => hχ hw i j) (fun hw => hσ hw i j))

/-- The separate active subtraction laws imply the weighted Gram theorem. -/
theorem kernel_gram_of_subtraction {G ι : Type*} [Sub G] [Fintype ι]
    {q w : ℚ} {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (v : ι → G)
    (hχ : w ≠ 0 → ∀ i j, (χ (v i - v j)).val.re = (χ (v i) / χ (v j)).val.re)
    (hσ : w ≠ 1 → ∀ i j, σ (v i - v j) = σ (v i) * σ (v j)) :
    let M := Matrix.of fun i j => (kernel χ σ w (v i) (v j) : ℝ)
    let F : Matrix ι (Fin 4) ℝ := Matrix.of fun i k => sampleFeatures χ σ v k i
    let D := Matrix.diagonal (featureWeights q w)
    let U := LinearMap.range Fᵀ.mulVecLin
    M.rank ≤ D.rank ∧
      (M.PosSemidef ↔ ∀ y : U, 0 ≤ y.val ⬝ᵥ (D *ᵥ y.val)) ∧
      ((∀ k, sampleFeatures χ σ v k ≠ 0 → 0 ≤ featureWeights q w k) → M.PosSemidef) := by
  exact kernel_gram v (fun i j =>
    weighted_subtraction_of_subtraction (v i) (v j)
      (fun hw => hχ hw i j) (fun hw => hσ hw i j))



end Subtraction

variable {G : Type*} [AddGroup G] {q w : ℚ}
variable {χ : G → unitary (Plane q)} {σ : G → ℚ}

/-- With the weighted subtraction law and nonnegative weights on active coordinates,
the remaining tests are sign normalization and separation by the active readings. -/
theorem isGramKernel_iff {G : Type*} [AddGroup G] {q w : ℚ}
    {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hq : 0 < w → ∀ g, (χ g).val.im ≠ 0 → 0 ≤ q)
    (H : ∀ x y,
      w * (χ (x - y)).val.re + (1 - w) * σ (x - y) =
        w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
          (1 - w) * (σ x * σ y)) :
    IsGramKernel 4 (kernel χ σ w) ↔
      (w < 1 → σ 0 = 1) ∧
      ∀ g, (0 < w → (χ g).val.re = 1) → (w < 1 → σ g = 1) → g = 0 := by
  have hphaseBounds (hw : 0 < w) (g : G) : |(χ g).val.re| ≤ 1 := by
    by_cases him : (χ g).val.im = 0
    · have hn : (χ g).val.re ^ 2 = 1 := by simpa [him] using plane_norm (χ g)
      rw [abs_le]
      constructor <;> nlinarith only [hn]
    · exact plane_re_bound (hq hw g him) (χ g)
  have hself (g : G) :
      w * (χ 0).val.re + (1 - w) * σ 0 =
        w + (1 - w) * (σ g * σ g) := by
    have hu : (χ g).val.re * (χ g).val.re +
        q * (χ g).val.im * (χ g).val.im = 1 := by
      nlinarith only [plane_norm (χ g)]
    simpa only [sub_self, hu, mul_one] using H g g
  have hdiag : kernel χ σ w 0 0 = 1 ↔ (w < 1 → σ 0 = 1) := by
    constructor
    · intro hk hs
      have hc : 0 < 1 - w := sub_pos.mpr hs
      have hn : w * (χ 0).val.re + (1 - w) * σ 0 = 1 := by
        have hk' := hk
        simp only [kernel, sub_self] at hk'
        linarith only [hk']
      have hz : (1 - w) * (σ 0 * σ 0 - 1) = 0 := by
        nlinarith only [hn, hself 0]
      have hsquare : σ 0 * σ 0 = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc.ne')
      have hprod : (σ 0 - 1) * (σ 0 + 1) = 0 := by
        nlinarith only [hsquare]
      rcases mul_eq_zero.mp hprod with hpos | hneg
      · exact sub_eq_zero.mp hpos
      · have hsneg : σ 0 = -1 := by linarith only [hneg]
        have hu : 0 ≤ w * (1 - (χ 0).val.re) :=
          active_mul_nonneg hw₀
            (fun hw => sub_nonneg.mpr (abs_le.mp (hphaseBounds hw 0)).2)
        rw [hsneg] at hn
        nlinarith only [hn, hu, hc]
    · intro hs0
      have hweighted_square : (1 - w) * (σ 0 * σ 0) = 1 - w := by
        by_cases hw : w = 1
        · simp [hw]
        · rw [hs0 (lt_of_le_of_ne hw₁ hw)]
          ring
      have hn : w * (χ 0).val.re + (1 - w) * σ 0 = 1 := by
        calc
          w * (χ 0).val.re + (1 - w) * σ 0 =
              w + (1 - w) * (σ 0 * σ 0) := hself 0
          _ = 1 := by rw [hweighted_square]; ring
      simp only [kernel, sub_self]
      linarith only [hn]
  have hsignBounds (hσ₀ : w < 1 → σ 0 = 1)
      (hs : w < 1) (g : G) : |σ g| ≤ 1 := by
    have hn := hdiag.mpr hσ₀
    simp only [kernel, sub_self] at hn
    have hz : (1 - w) * (σ g * σ g - 1) = 0 := by
      nlinarith only [hn, hself g]
    have hsquare : σ g * σ g = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_pos.mpr hs).ne')
    rw [abs_le]
    constructor <;> nlinarith only [hsquare]
  have hlevels (hσ₀ : w < 1 → σ 0 = 1) (x y : G) :
      kernel χ σ w x y = 1 ↔
        (0 < w → (χ (x - y)).val.re = 1) ∧ (w < 1 → σ (x - y) = 1) :=
    kernel_eq_one_iff hw₀ hw₁ x y
      (fun hw => (abs_le.mp (hphaseBounds hw (x - y))).2)
      (fun hs => (abs_le.mp (hsignBounds hσ₀ hs (x - y))).2)
  have hgram {ι : Type} [Fintype ι] (v : ι → G) :=
    kernel_gram v (fun i j => H (v i) (v j))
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
      rank := fun _ v => (hgram v).1.trans (by exact (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 4)) }
    · intro x y
      have happly (x y : G) := kernel_apply x y (H x y)
      rw [happly x y, happly y x]
      ring
    · intro x y
      have hχb (hw : 0 < w) := abs_le.mp (hphaseBounds hw (x - y))
      have hσb (hs : w < 1) := abs_le.mp (hsignBounds hσ₀ hs (x - y))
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

/-- The original active subtraction hypotheses imply the weighted whole-carrier theorem. -/
theorem isGramKernel_iff_of_subtraction {G : Type*} [AddGroup G] {q w : ℚ}
    {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (hq : 0 < w → ∀ g, (χ g).val.im ≠ 0 → 0 ≤ q)
    (hχ : 0 < w → ∀ x y, (χ (x - y)).val.re = (χ x / χ y).val.re)
    (hσ : w < 1 → ∀ x y, σ (x - y) = σ x * σ y) :
    IsGramKernel 4 (kernel χ σ w) ↔
      (w < 1 → σ 0 = 1) ∧
      ∀ g, (0 < w → (χ g).val.re = 1) → (w < 1 → σ g = 1) → g = 0 := by
  exact isGramKernel_iff hw₀ hw₁ hq (fun x y =>
    weighted_subtraction_of_subtraction x y
      (fun hw => hχ (lt_of_le_of_ne hw₀ hw.symm) x y)
      (fun hw => hσ (lt_of_le_of_ne hw₁ hw) x y))

/-- The four unscaled feature coordinates at a carrier point. -/
@[expose] def featureRow {G : Type*} {q : ℚ}
    (χ : G → unitary (Plane q)) (σ : G → ℚ) (g : G) : Fin 4 → ℝ :=
  fun k => sampleFeatures χ σ (fun x : G => x) k g

/-- The actual span of the carrier's feature rows. -/
def featureSpan {G : Type*} {q : ℚ}
    (χ : G → unitary (Plane q)) (σ : G → ℚ) : Submodule ℝ (Fin 4 → ℝ) :=
  Submodule.span ℝ (Set.range (featureRow χ σ))

/-- The signed quadratic form whose restriction governs sample positivity. -/
@[expose] noncomputable def weightedSquare (q w : ℚ) (z : Fin 4 → ℝ) : ℝ :=
  z ⬝ᵥ (Matrix.diagonal (featureWeights q w) *ᵥ z)

private theorem sampled_mulVec_eq_sum {G ι : Type*} [Fintype ι] {q : ℚ}
    (χ : G → unitary (Plane q)) (σ : G → ℚ) (v : ι → G) (c : ι → ℝ) :
    (Matrix.of fun i k => sampleFeatures χ σ v k i)ᵀ *ᵥ c =
      ∑ i, c i • featureRow χ σ (v i) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change sampleFeatures χ σ v k i * c i = c i * sampleFeatures χ σ v k i
  exact mul_comm _ _

private theorem sampled_image_mem_span {G ι : Type*} [Fintype ι] {q : ℚ}
    (χ : G → unitary (Plane q)) (σ : G → ℚ) (v : ι → G)
    (z : LinearMap.range (Matrix.of fun i k => sampleFeatures χ σ v k i)ᵀ.mulVecLin) :
    (z : Fin 4 → ℝ) ∈ featureSpan χ σ := by
  obtain ⟨c, hc⟩ := z.property
  change (Matrix.of fun i k => sampleFeatures χ σ v k i)ᵀ *ᵥ c = z.val at hc
  rw [← hc, sampled_mulVec_eq_sum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨v i, rfl⟩)

/-- Testing the signed form on the whole feature span is equivalent to testing
positive semidefiniteness on every finite sample. -/
private theorem all_samples_psd_iff_span {G : Type*} [Sub G] {q w : ℚ}
    {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (H : ∀ x y,
      w * (χ (x - y)).val.re + (1 - w) * σ (x - y) =
        w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
          (1 - w) * (σ x * σ y)) :
    (∀ n (v : Fin n → G),
      (Matrix.of fun i j => (kernel χ σ w (v i) (v j) : ℝ)).PosSemidef) ↔
      ∀ z : featureSpan χ σ, 0 ≤ weightedSquare q w z.val := by
  classical
  constructor
  · intro hall z
    have hz : z.val ∈ Submodule.span ℝ (featureRow χ σ '' Set.univ) := by
      simpa only [Set.image_univ, featureSpan] using z.property
    obtain ⟨t, _, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ).mp hz
    let v : t → G := fun i => i.val
    let e : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
    have hp := (hall (Fintype.card t) (fun i => v (e.symm i))).submatrix e
    have hfinite :
        (Matrix.of fun i j : t => (kernel χ σ w (v i) (v j) : ℝ)).PosSemidef := by
      simpa only [Matrix.submatrix, Matrix.of_apply, Equiv.symm_apply_apply] using hp
    have hrepr :
        (Matrix.of fun i k => sampleFeatures χ σ v k i)ᵀ.mulVecLin c = z.val := by
      change (Matrix.of fun i k => sampleFeatures χ σ v k i)ᵀ *ᵥ c = z.val
      exact (sampled_mulVec_eq_sum χ σ v c).trans hc
    exact ((kernel_gram v (fun i j => H (v i) (v j))).2.1.mp hfinite)
      ⟨z.val, ⟨c, hrepr⟩⟩
  · intro hspan n v
    apply ((kernel_gram v (fun i j => H (v i) (v j))).2.1).mpr
    intro z
    change 0 ≤ weightedSquare q w z.val
    exact hspan ⟨z.val, sampled_image_mem_span χ σ v z⟩

private theorem kernel_eq_feature_pairing {G : Type*} [Sub G] {q w : ℚ}
    {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (H : ∀ x y,
      w * (χ (x - y)).val.re + (1 - w) * σ (x - y) =
        w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
          (1 - w) * (σ x * σ y)) (x y : G) :
    (kernel χ σ w x y : ℝ) =
      featureRow χ σ x ⬝ᵥ (Matrix.diagonal (featureWeights q w) *ᵥ featureRow χ σ y) := by
  rw [kernel_apply x y (H x y)]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, featureRow, sampleFeatures, featureWeights,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  push_cast
  ring

private theorem kernel_symmetric_of_weighted {G : Type*} [Sub G] {q w : ℚ}
    {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (H : ∀ x y,
      w * (χ (x - y)).val.re + (1 - w) * σ (x - y) =
        w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
          (1 - w) * (σ x * σ y)) (x y : G) :
    kernel χ σ w x y = kernel χ σ w y x := by
  rw [kernel_apply x y (H x y), kernel_apply y x (H y x)]
  ring

/-- With unit diagonal, signed feature distance is twice the overlap deficit. -/
private theorem weightedSquare_sub_features {G : Type*} [AddGroup G] {q w : ℚ}
    {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (H : ∀ x y,
      w * (χ (x - y)).val.re + (1 - w) * σ (x - y) =
        w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
          (1 - w) * (σ x * σ y))
    (hN : w * (χ 0).val.re + (1 - w) * σ 0 = 1) (x y : G) :
    weightedSquare q w (featureRow χ σ x - featureRow χ σ y) =
      2 * (1 - (kernel χ σ w x y : ℝ)) := by
  have hn (g : G) : kernel χ σ w g g = 1 := by
    simp only [kernel, sub_self]
    linarith only [hN]
  simp only [weightedSquare, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [← kernel_eq_feature_pairing H x x, ← kernel_eq_feature_pairing H x y,
    ← kernel_eq_feature_pairing H y x, ← kernel_eq_feature_pairing H y y,
    hn x, hn y, kernel_symmetric_of_weighted H y x]
  push_cast
  ring

/-- For arbitrary signed coefficients, normalization, positivity on the actual
feature span, the lower overlap bound, and trivial null distance give the exact
whole-carrier criterion. Positivity itself supplies the upper overlap bound. -/
theorem isGramKernel_iff_span {G : Type*} [AddGroup G] {q w : ℚ}
    {χ : G → unitary (Plane q)} {σ : G → ℚ}
    (H : ∀ x y,
      w * (χ (x - y)).val.re + (1 - w) * σ (x - y) =
        w * ((χ x).val.re * (χ y).val.re + q * (χ x).val.im * (χ y).val.im) +
          (1 - w) * (σ x * σ y)) :
    IsGramKernel 4 (kernel χ σ w) ↔
      (w * (χ 0).val.re + (1 - w) * σ 0 = 1) ∧
      (∀ z : featureSpan χ σ, 0 ≤ weightedSquare q w z.val) ∧
      (∀ g, -1 ≤ w * (χ g).val.re + (1 - w) * σ g) ∧
      (∀ g, weightedSquare q w (featureRow χ σ g - featureRow χ σ 0) = 0 → g = 0) := by
  constructor
  · intro hK
    have hN : w * (χ 0).val.re + (1 - w) * σ 0 = 1 := by
      have h := hK.normalized 0
      simp only [kernel, sub_self] at h
      linarith only [h]
    refine ⟨hN, (all_samples_psd_iff_span H).mp hK.psd, ?_, ?_⟩
    · intro g
      have h := (hK.bounds g 0).1
      simp only [kernel, sub_zero] at h
      linarith only [h]
    · intro g hzero
      have hd := weightedSquare_sub_features H hN g 0
      have hreal : (kernel χ σ w g 0 : ℝ) = 1 := by
        linarith only [hd, hzero]
      have hrat : kernel χ σ w g 0 = 1 := by exact_mod_cast hreal
      exact hK.separates g 0 hrat
  · rintro ⟨hN, hspan, hlower, hseparates⟩
    refine {
      symmetric := kernel_symmetric_of_weighted H
      translate := fun x y a => by simp only [kernel, add_sub_add_right_eq_sub]
      normalized := ?_
      bounds := ?_
      separates := ?_
      psd := (all_samples_psd_iff_span H).mpr hspan
      rank := fun n v => (kernel_gram v (fun i j => H (v i) (v j))).1.trans (by exact (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 4)) }
    · intro x
      simp only [kernel, sub_self]
      linarith only [hN]
    · intro x y
      constructor
      · have h := hlower (x - y)
        unfold kernel
        linarith only [h]
      · have hx : featureRow χ σ x ∈ featureSpan χ σ :=
          Submodule.subset_span ⟨x, rfl⟩
        have hy : featureRow χ σ y ∈ featureSpan χ σ :=
          Submodule.subset_span ⟨y, rfl⟩
        have hp := hspan ⟨featureRow χ σ x - featureRow χ σ y,
          Submodule.sub_mem _ hx hy⟩
        have hd := weightedSquare_sub_features H hN x y
        have hreal : (kernel χ σ w x y : ℝ) ≤ 1 := by
          linarith only [hp, hd]
        exact_mod_cast hreal
    · intro x y hxy
      apply sub_eq_zero.mp
      apply hseparates (x - y)
      have hz : kernel χ σ w (x - y) 0 = 1 := by
        simpa only [kernel, sub_zero] using hxy
      rw [weightedSquare_sub_features H hN (x - y) 0, hz]
      norm_num



end Omega.Geometry.FixedCarrierGramRank.CharacterGram
