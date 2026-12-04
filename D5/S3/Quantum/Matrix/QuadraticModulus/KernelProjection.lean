/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/KernelProjection
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/KernelProjection
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: The actual full complex cancellation kernel has the genuine spectral Gram projector. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.FiberSupport
import D5.S3.Quantum.Matrix.QuadraticModulus.SupportedSource
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The actual spectral kernel projector

The real cancellation matrix retains BOTH real and imaginary coordinates
of the same complex source map. Its Gram kernel is the original full
cancellation kernel. The inverse is the genuine spectral supported inverse.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder

namespace D5.S3.Quantum.Matrix.QuadraticModulus

private theorem spectral_kernel_projection {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.IsHermitian) :
    (G.toEuclideanLin.ker).starProjection =
      ((1 - supportedInverse hG * G).toEuclideanLin).toContinuousLinearMap := by
  rw [inverse_mul_source hG]
  ext x
  let s := supportProjection hG
  change (G.toEuclideanLin.ker).starProjection x = (1 - s).toEuclideanLin x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change G.toEuclideanLin ((1 - s).toEuclideanLin x) = 0
    have hz : G * (1 - s) = 0 := by
      simp only [mul_sub, mul_one, s, source_mul_support hG, sub_self]
    have he := congrArg (fun A : Matrix n n ℝ => A.toEuclideanLin x) hz
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, map_zero, LinearMap.zero_apply] using he
  · intro w hw
    have hsub : x - (1 - s).toEuclideanLin x = s.toEuclideanLin x := by
      simp only [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_one, LinearMap.id_apply]
      abel
    have hsw : s.toEuclideanLin w = 0 := by
      dsimp only [s]
      rw [← inverse_mul_source hG]
      change (supportedInverse hG * G).toLpLin 2 2 w = 0
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      change (supportedInverse hG).toEuclideanLin (G.toEuclideanLin w) = 0
      rw [show G.toEuclideanLin w = 0 from hw, map_zero]
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (supportProjection_isHermitian hG)
    rw [hsub, hsym x w, hsw, inner_zero_right]

private theorem real_gram_kernel_projection {n k : Type*}
    [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (M : Matrix k n ℝ) :
    let hG : (Mᵀ * M).IsHermitian := by
      simpa using Matrix.isHermitian_conjTranspose_mul_self M
    (M.toEuclideanLin.ker).starProjection =
      ((1 - supportedInverse hG * (Mᵀ * M)).toEuclideanLin).toContinuousLinearMap := by
  dsimp only
  have hk : ((Mᵀ * M).toEuclideanLin).ker = M.toEuclideanLin.ker := by
    have he := LinearMap.ker_adjoint_comp_self M.toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← Matrix.toLpLin_mul_same] at he
    simpa using he
  rw [← hk]
  exact spectral_kernel_projection _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real matrix contains every real AND imaginary coordinate of the
same actual cancellation map; no independently fitted Gram is allowed. -/
def sourceRealCancellationMatrix (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (F : Matrix ι (Fin 2) ℂ) :
    Matrix (ι × Fin 2) (Fin 4) ℝ :=
  fun i j => if i.2 = 0 then
    (sourceCancellationMap h B F (EuclideanSpace.single j 1) i.1).re
  else (sourceCancellationMap h B F (EuclideanSpace.single j 1) i.1).im

private theorem cancellation_basis_expansion (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (F : Matrix ι (Fin 2) ℂ) (q : SpinorSpace) :
    sourceCancellationMap h B F q =
      ∑ j : Fin 4, q j • sourceCancellationMap h B F (EuclideanSpace.single j 1) := by
  have hq : q = ∑ j : Fin 4, q j • EuclideanSpace.single j 1 := by
    ext i
    simp [PiLp.single_apply]
  calc
    _ = sourceCancellationMap h B F (∑ j : Fin 4, q j • EuclideanSpace.single j 1) :=
      congrArg (sourceCancellationMap h B F) hq
    _ = _ := by rw [map_sum]; simp only [map_smul]

private theorem sourceRealCancellationMatrix_apply (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (F : Matrix ι (Fin 2) ℂ) (q : SpinorSpace)
    (i : ι) (a : Fin 2) :
    (sourceRealCancellationMatrix h B F).toEuclideanLin q (i, a) =
      if a = 0 then (sourceCancellationMap h B F q i).re
      else (sourceCancellationMap h B F q i).im := by
  rw [cancellation_basis_expansion h B F q]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct, sourceRealCancellationMatrix]
  fin_cases a <;> simp [Finset.sum_apply, mul_comm]

/-- The full complex source kernel and the real matrix kernel agree in
both directions, with every complex equation retained. -/
theorem source_real_cancellation_kernel (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (F : Matrix ι (Fin 2) ℂ) :
    (sourceRealCancellationMatrix h B F).toEuclideanLin.ker =
      sourceCancellationKernel h B F := by
  ext q
  change (sourceRealCancellationMatrix h B F).toEuclideanLin q = 0 ↔
    sourceCancellationMap h B F q = 0
  constructor
  · intro hq
    ext i
    apply Complex.ext
    · have he := congrArg (fun x : EuclideanSpace ℝ (ι × Fin 2) => x (i, 0)) hq
      simpa only [sourceRealCancellationMatrix_apply, if_pos rfl,
        PiLp.zero_apply, Pi.zero_apply, Complex.zero_re] using he
    · have he := congrArg (fun x : EuclideanSpace ℝ (ι × Fin 2) => x (i, 1)) hq
      simpa only [sourceRealCancellationMatrix_apply, Fin.one_ne_zero, if_false,
        PiLp.zero_apply, Pi.zero_apply, Complex.zero_im] using he
  · intro hq
    ext i
    rcases i with ⟨i, a⟩
    rw [sourceRealCancellationMatrix_apply, hq]
    fin_cases a <;> simp

/-- The projector used in the evaluated physical support formula is exactly
I-G4dagger G4 for the ACTUAL real cancellation Gram. The supported inverse
is spectral, and the formula covers every singular and zero Gram. -/
theorem source_kernel_spectral_projection (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (F : Matrix ι (Fin 2) ℂ) :
    let M := sourceRealCancellationMatrix h B F
    let hG : (Mᵀ * M).IsHermitian := by
      simpa using Matrix.isHermitian_conjTranspose_mul_self M
    (sourceCancellationKernel h B F).starProjection =
      ((1 - supportedInverse hG * (Mᵀ * M)).toEuclideanLin).toContinuousLinearMap := by
  dsimp only
  rw [← source_real_cancellation_kernel h B F]
  exact real_gram_kernel_projection _

end D5.S3.Quantum.Matrix.QuadraticModulus
