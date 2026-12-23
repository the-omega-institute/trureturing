/- GID: D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Matrix and vector interfaces for stratified unit norm tight frames. -/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators InnerProductSpace Matrix

namespace D5.S3.QuantumBounds.Designs.StratifiedTightFrames

variable {𝕜 : Type*} [RCLike 𝕜]
variable {D N : ℕ}

abbrev Frames (𝕜 : Type*) (D N : ℕ) := Matrix (Fin D) (Fin N) 𝕜

/-- A synthesis matrix with unit columns and frame operator `(N/D) I`. -/
def IsUNTF (A : Frames 𝕜 D N) : Prop :=
  (∀ i, (Aᴴ * A) i i = 1) ∧ A * Aᴴ = ((N : 𝕜) / D) • 1

noncomputable def target (D N : ℕ) : ℝ :=
  ((N : ℝ) - D) / ((D : ℝ) * ((N : ℝ) - 1))

noncomputable def sqGram (A : Frames 𝕜 D N) (i j : Fin N) : ℝ :=
  ‖(Aᴴ * A) i j‖ ^ 2

def column (A : Frames 𝕜 D N) (i : Fin N) : EuclideanSpace 𝕜 (Fin D) :=
  WithLp.toLp 2 (A.col i)

private theorem gram_entry_eq_inner (A : Frames 𝕜 D N) (i j : Fin N) :
    (Aᴴ * A) i j = ⟪column A i, column A j⟫_𝕜 := by
  rw [Matrix.mul_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [column, Matrix.conjTranspose_apply, RCLike.inner_apply, RCLike.star_def]
  exact mul_comm _ _

theorem sqGram_eq_inner (A : Frames 𝕜 D N) (i j : Fin N) :
    sqGram A i j = ‖⟪column A i, column A j⟫_𝕜‖ ^ 2 := by
  rw [sqGram, gram_entry_eq_inner]

/-- The synthesis-matrix equations imply the vector unit-norm and tightness identities. -/
theorem untf_columns (A : Frames 𝕜 D N) (hA : IsUNTF A) :
    (∀ i, ‖column A i‖ = 1) ∧
    ∀ x : EuclideanSpace 𝕜 (Fin D),
      ∑ i, ‖⟪column A i, x⟫_𝕜‖ ^ 2 = ((N : ℝ) / D) * ‖x‖ ^ 2 := by
  constructor
  · intro i
    have h := hA.1 i
    rw [gram_entry_eq_inner] at h
    have hre := congrArg (RCLike.re : 𝕜 → ℝ) h
    rw [inner_self_eq_norm_sq, RCLike.one_re] at hre
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hre)
  · intro x
    let w := Aᴴ.toEuclideanLin x
    have hcoord (i : Fin N) : w i = ⟪column A i, x⟫_𝕜 := by
      change (∑ k, Aᴴ i k * x k) = _
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp only [column, Matrix.conjTranspose_apply, RCLike.inner_apply, RCLike.star_def]
      exact mul_comm _ _
    have hop : A.toEuclideanLin w = ((N : 𝕜) / D) • x := by
      change ((Matrix.toLpLin 2 2 A).comp (Matrix.toLpLin 2 2 Aᴴ)) x = _
      rw [← Matrix.toLpLin_mul_same, hA.2, map_smul, Matrix.toLpLin_one]
      rfl
    have hinner : ⟪w, w⟫_𝕜 = ⟪x, A.toEuclideanLin w⟫_𝕜 := by
      change ⟪Aᴴ.toEuclideanLin x, w⟫_𝕜 = _
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      exact A.toEuclideanLin.adjoint_inner_left w x
    simp_rw [← hcoord]
    rw [← EuclideanSpace.norm_sq_eq, norm_sq_eq_re_inner (𝕜 := 𝕜), hinner,
      hop, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_natCast (K := 𝕜) N, ← RCLike.ofReal_natCast (K := 𝕜) D,
      ← RCLike.ofReal_div, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- The ordered UNTF space has the topology of its synthesis matrices. -/
abbrev UNTF (𝕜 : Type*) [RCLike 𝕜] (D N : ℕ) :=
  {A : Frames 𝕜 D N // IsUNTF A}

/-- The exact target form of Definition 3.2 with `R > 0`. -/
def IsSUNTF {R : ℕ} (A : Fin R → Frames 𝕜 D N) : Prop :=
  0 < R ∧ (∀ r, IsUNTF (A r)) ∧
    ∀ i j, i ≠ j → (∑ r, sqGram (A r) i j) / (R : ℝ) = target D N

section VectorFrames

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit-norm and tightness conditions for an indexed real frame. -/
def IsVectorUNTF [Fintype ι] (f : ι → E) : Prop :=
  (∀ i, ‖f i‖ = 1) ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, ∑ i, ⟪f i, z⟫_ℝ ^ 2 = c * ‖z‖ ^ 2

end VectorFrames

/-- The real synthesis matrix whose columns are the given indexed vectors. -/
def synthesis (f : Fin N → EuclideanSpace ℝ (Fin D)) : Frames ℝ D N :=
  fun k i => f i k

/-- Recover the synthesis equations and their exact tight bound from the vector API. -/
theorem isUNTF_synthesis (hD : 0 < D) {f : Fin N → EuclideanSpace ℝ (Fin D)}
    (hf : IsVectorUNTF f) : IsUNTF (synthesis f) := by
  classical
  obtain ⟨hn, c, _, ht⟩ := hf
  let A := synthesis f
  have hgram (i : Fin N) : (Aᴴ * A) i i = 1 := by
    rw [← inner_matrix_col_col, show WithLp.toLp 2 (Aᵀ i) = f i from rfl,
      real_inner_self_eq_norm_sq, hn, one_pow]
  let T : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
    (A * Aᴴ).toEuclideanLin - c • LinearMap.id
  have hT : T.IsSymmetric := by
    have hherm : (A * Aᴴ).IsHermitian := by
      change (A * Aᴴ)ᴴ = A * Aᴴ
      simp
    have hid : (c • (LinearMap.id : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] _)).IsSymmetric := by
      intro x y
      change ⟪c • x, y⟫_ℝ = ⟪x, c • y⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right]
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hherm).sub hid
  have hzero : T = 0 := hT.inner_map_self_eq_zero.mp (fun x => by
    let w := Aᴴ.toEuclideanLin x
    have hw (i : Fin N) : w i = ⟪f i, x⟫_ℝ := by
      change (∑ k, Aᴴ i k * x k) = _
      rw [PiLp.inner_apply]
      simp [A, synthesis, Matrix.conjTranspose_apply, RCLike.inner_apply, mul_comm]
    have hcomp : (A * Aᴴ).toEuclideanLin x = A.toEuclideanLin w := by
      change Matrix.toLpLin 2 2 (A * Aᴴ) x = _
      rw [Matrix.toLpLin_mul_same]
      rfl
    have hadj : ⟪A.toEuclideanLin w, x⟫_ℝ = ⟪w, w⟫_ℝ := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change ⟪(A * Aᴴ).toEuclideanLin x - c • x, x⟫_ℝ = 0
    rw [inner_sub_left, hcomp, hadj, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq w]
    simp_rw [hw]
    rw [ht, sub_self])
  have hframe : A * Aᴴ = c • 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [map_smul, Matrix.toLpLin_one]
    exact sub_eq_zero.mp hzero
  have htrace : (N : ℝ) = c * (D : ℝ) := by
    calc
      (N : ℝ) = (Aᴴ * A).trace := by
        simp only [Matrix.trace, Matrix.diag, hgram, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = (A * Aᴴ).trace := Matrix.trace_mul_comm _ _
      _ = c * (D : ℝ) := by
        rw [hframe, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hc : c = (N : ℝ) / D := (eq_div_iff hD').mpr htrace.symm
  exact ⟨hgram, hc ▸ hframe⟩


/-- Positive-dimensional synthesis matrices give real unit norm tight vector families. -/
theorem isVectorUNTF_columns (hD : 0 < D) (hN : 0 < N) (A : Frames ℝ D N)
    (h : IsUNTF A) : IsVectorUNTF (column A) := by
  obtain ⟨hn, ht⟩ := untf_columns A h
  refine ⟨hn, (N : ℝ) / D, div_pos ?_ ?_, ?_⟩
  · exact_mod_cast hN
  · exact_mod_cast hD
  · simpa only [Real.norm_eq_abs, sq_abs] using ht

end D5.S3.QuantumBounds.Designs.StratifiedTightFrames
