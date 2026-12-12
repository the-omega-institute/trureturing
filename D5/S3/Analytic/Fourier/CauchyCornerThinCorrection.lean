/- GID: D5/S3/Analytic/Fourier/CauchyCornerThinCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerThinCorrection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full trace norm of the two-row approximation to a thin Cauchy corner. -/

import D5.S3.Quantum.Analysis.Hankel.TraceClassSeries
import D5.S3.Quantum.Analysis.TraceClass.IsometricTransport
import D5.S3.Quantum.Analysis.TraceClass.Dilation
import D5.S0.Observation.MatrixTracePowerSum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # Trace-norm identity for the two-row Cauchy approximation -/

set_option autoImplicit false

noncomputable section

open InnerProductSpace ContinuousLinearMap
open scoped ComplexOrder MatrixOrder InnerProductSpace
open D5.S3.Quantum.Analysis.Hankel (rankOneTrace)
open D5.S3.Quantum.Analysis.TraceClass (isometricSandwich isometricSandwich_traceNorm)
open D5.S3.Quantum.Analysis.TraceClass.Dilation (traceNorm_star_eq)
open D5.S0.Observation.MatrixTracePowerSum (trace_pow_add_two)

namespace D5.S3.Analytic.Fourier.CauchyCornerThinCorrection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "E₂" => EuclideanSpace ℂ (Fin 2)
local notation "Φ" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

private theorem traceNorm_sq_of_two_row_factorization (J : E₂ →ₗᵢ[ℂ] H)
    (F : H →L[ℂ] H) (hF : IsTraceClass F) (G : Matrix (Fin 2) (Fin 2) ℂ)
    (hG : G.PosSemidef) (hGram : F * star F = isometricSandwich J (Φ G)) :
    traceNorm F hF ^ 2 = G.trace.re + 2 * Real.sqrt G.det.re := by
  let J₀ := J.toContinuousLinearMap
  let S := Φ (CFC.sqrt G)
  let P := isometricSandwich J S
  have hS : 0 ≤ S := map_nonneg Φ (CFC.sqrt_nonneg G)
  have hP : 0 ≤ P := by
    apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
    simpa only [P, isometricSandwich, J₀, comp_assoc] using
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hS).conj_adjoint J₀
  have hleft : J₀.adjoint ∘L J₀ = 1 :=
    (norm_map_iff_adjoint_comp_self _).mp J.norm_map
  have hSsq : S * S = Φ G := by
    change Φ (CFC.sqrt G) * Φ (CFC.sqrt G) = Φ G
    rw [← map_mul, CFC.sqrt_mul_sqrt_self G hG.nonneg]
  have hPsq : P * P = F * star F := by
    rw [hGram, ← hSsq]
    have hcancel (x : E₂) : J₀.adjoint (J₀ x) = x := DFunLike.congr_fun hleft x
    ext1 x
    change J₀ (S (J₀.adjoint (J₀ (S (J₀.adjoint x))))) = J₀ (S (S (J₀.adjoint x)))
    rw [hcancel]
  have habs : CFC.abs (star F) = P := by
    change CFC.sqrt (star (star F) * star F) = P
    rw [star_star]
    exact CFC.sqrt_unique hPsq hP
  obtain ⟨hPtc, htransport⟩ :=
    isometricSandwich_traceNorm J S (isTraceClass_of_finiteDimensional S)
  have hsame : traceNorm (star F) (isTraceClass_star hF) = traceNorm P hPtc := by
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
    rw [traceNorm_eq_of_hilbertBasis (isTraceClass_star hF) b,
      traceNorm_eq_of_hilbertBasis hPtc b, habs,
      CFC.abs_of_nonneg P hP]
  have hfinite :
      traceNorm S (isTraceClass_of_finiteDimensional S) = (CFC.sqrt G).trace.re := by
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ E₂
    let : Finite w := b.orthonormal.linearIndependent.finite
    let : Fintype w := Fintype.ofFinite w
    rw [traceNorm_eq_of_hilbertBasis _ b, CFC.abs_of_nonneg S hS, tsum_fintype,
      ← Complex.re_sum]
    have ht : LinearMap.trace ℂ E₂ S.toLinearMap = (CFC.sqrt G).trace := by
      change LinearMap.trace ℂ _ (Matrix.toEuclideanLin (CFC.sqrt G)) = _
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
    rw [← ht, trace_eq_sum_inner_hilbertBasis_of_finiteDimensional _ b, tsum_fintype]
  rw [← traceNorm_star_eq hF, hsame, htransport, hfinite]
  have hR : (CFC.sqrt G).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hi := (Complex.nonneg_iff.mp hR.trace_nonneg).2
  have hdet : (CFC.sqrt G).det = (Real.sqrt G.det.re : ℂ) := by
    rw [hG.det_sqrt, RCLike.sqrt_of_nonneg hG.det_nonneg]
    rfl
  have hs := congrArg Complex.re (trace_pow_add_two (CFC.sqrt G) 0)
  norm_num [pow_two] at hs
  rw [CFC.sqrt_mul_sqrt_self G hG.nonneg, hdet] at hs
  norm_num [Complex.sub_re, Complex.mul_re, hi.symm] at hs
  nlinarith only [hs]

/-- The squared full trace norm of two rank-one terms with orthonormal output vectors.
The input Gram matrix can be singular, including when either input vector vanishes. -/
theorem traceNorm_sq_two_rows (u v : Fin 2 → H) (hu : Orthonormal ℂ u) :
    ‖rankOneTrace (u 0) (v 0) + rankOneTrace (u 1) (v 1)‖ ^ 2 =
      (Matrix.gram ℂ v).trace.re + 2 * Real.sqrt (Matrix.gram ℂ v).det.re := by
  classical
  let b : OrthonormalBasis (Fin 2) ℂ E₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  let j : E₂ →ₗ[ℂ] H := b.toBasis.constr ℂ u
  have hj (i : Fin 2) : j (b.toBasis i) = u i := b.toBasis.constr_basis ℂ u i
  have hju : Orthonormal ℂ (j ∘ b.toBasis) :=
    (show j ∘ b.toBasis = u from funext hj).symm ▸ hu
  let J : E₂ →ₗᵢ[ℂ] H := j.isometryOfOrthonormal
    (b.coe_toBasis.symm ▸ b.orthonormal) hju
  let K : E₂ →L[ℂ] H := (b.toBasis.constr ℂ v).toContinuousLinearMap
  let T := rankOneTrace (u 0) (v 0) + rankOneTrace (u 1) (v 1)
  have hJ (i : Fin 2) : J (b i) = u i := hj i
  have hK (i : Fin 2) : K (b i) = v i := b.toBasis.constr_basis ℂ v i
  have hT : T.1 = J.toContinuousLinearMap ∘L K.adjoint := by
    ext1 x
    change rankOne ℂ (u 0) (v 0) x + rankOne ℂ (u 1) (v 1) x = J (K.adjoint x)
    conv_rhs => rw [← b.sum_repr' (K.adjoint x)]
    simp only [Fin.sum_univ_two, map_add, map_smul, hJ, adjoint_inner_right, hK, rankOne_apply]
  have hG : K.adjoint ∘L K = Φ (Matrix.gram ℂ v) := by
    apply ContinuousLinearMap.coe_injective
    change (K.adjoint ∘L K).toLinearMap = Matrix.toEuclideanLin (Matrix.gram ℂ v)
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
    rw [LinearMap.toMatrix_toLin]
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr ((K.adjoint ∘L K) (b j)) i = _
    rw [OrthonormalBasis.repr_apply_apply, comp_apply, adjoint_inner_right, hK, hK]
    rfl
  have hGram : T.1 * star T.1 = isometricSandwich J (Φ (Matrix.gram ℂ v)) := by
    rw [hT, star_eq_adjoint, adjoint_comp, adjoint_adjoint, ← hG]
    simp only [mul_def, isometricSandwich, comp_assoc]
  change ‖T‖ ^ 2 = _
  rw [TraceClass.norm_eq_traceNorm T]
  exact traceNorm_sq_of_two_row_factorization J T.1 (TraceClass.isTraceClass_coe T)
    _ (Matrix.posSemidef_gram ℂ v) hGram

end D5.S3.Analytic.Fourier.CauchyCornerThinCorrection
