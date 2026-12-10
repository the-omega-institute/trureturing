/- GID: D5/S3/Quantum/Analysis/TraceClass/FinitePinching
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/TraceClass/FinitePinching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact trace-norm additivity and collective contraction for finite orthogonal blocks. -/

import D5.S3.Quantum.Analysis.TraceClass.FiniteCompression
import D5.S3.Quantum.Analysis.TraceClass.Pairing
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Finite orthogonal pinching in the trace-class norm

This Lean proof of classical trace-norm additivity and pinching contractivity applies to
complete complex Hilbert spaces and allows partial or empty finite projection families.
-/

noncomputable section

open scoped BigOperators ComplexOrder InnerProductSpace
open TraceClass

namespace TraceClassCompression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem pairing_compress (P A : H →L[ℂ] H) (T : TraceClass H) :
    tracePairingLinearMap A (compress P T) = tracePairingLinearMap (P * A * P) T := by
  let S := (A * P) * T.1
  have hS : IsTraceClass S := isTraceClass_mul_coe (A * P) T
  have cycle := trace_mul_cycle (A := P) hS
  have left : A * (compress P T).1 = S * P := by
    change A * (P * T.1 * P) = ((A * P) * T.1) * P
    simp only [mul_assoc]
  have right : (P * A * P) * T.1 = P * S := by
    dsimp [S]
    simp only [mul_assoc]
  simp only [tracePairingLinearMap_apply]
  exact (trace_transport left _).trans (cycle.symm.trans (trace_transport right _).symm)

private theorem re_pairing_polar (T : TraceClass H) :
    (tracePairingLinearMap (star (Polar.polarFactor T.1)) T).re = ‖T‖ := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have h := isTraceClass_mul_coe (star (Polar.polarFactor T.1)) T
  rw [tracePairingLinearMap_apply, trace_eq_of_hilbertBasis h b,
    Complex.re_tsum (summable_trace_diagonal_of_isTraceClass h b),
    norm_eq_traceNorm, traceNorm_eq_of_hilbertBasis _ b]
  simp only [Polar.star_polarFactor_mul_self, Polar.absOperator]

/-- The trace norm of a finite orthogonal block sum is the sum of its block trace norms,
and this sum is bounded by the input trace norm, even for an incomplete family. -/
theorem norm_sum_compress_eq_and_le {ι : Type*} [Fintype ι]
    (P : ι → H →L[ℂ] H) (hP : ∀ i, IsStarProjection (P i))
    (horth : ∀ i j, i ≠ j → P i * P j = 0) (T : TraceClass H) :
    ‖∑ i, compress (P i) T‖ = ∑ i, ‖compress (P i) T‖ ∧
      (∑ i, ‖compress (P i) T‖) ≤ ‖T‖ := by
  classical
  let X := fun i => compress (P i) T
  let A := fun i => star (Polar.polarFactor (X i).1)
  let B := fun i => P i * A i * P i
  let W := ∑ i, B i
  let Q := ∑ i, P i
  have hp i := (hP i).isIdempotentElem.eq
  have hs i := (hP i).isSelfAdjoint.star_eq
  have hQP (i : ι) : Q * P i = P i := by
    rw [show Q = ∑ j, P j from rfl, Finset.sum_mul, Finset.sum_eq_single i]
    · exact hp i
    · exact fun j _ hji => horth j i hji
    · simp
  have hQ : IsStarProjection Q := by
    refine isStarProjection_iff'.2 ⟨?_, ?_⟩
    · change Q * (∑ i, P i) = ∑ i, P i
      simp only [Finset.mul_sum, hQP]
    · change star (∑ i, P i) = ∑ i, P i
      simp only [star_sum, hs]
  have hPB (i : ι) : P i * B i = B i := by
    change P i * (P i * A i * P i) = P i * A i * P i
    simp only [← mul_assoc, hp]
  have hBP (i : ι) : B i * P i = B i := by
    change P i * A i * P i * P i = P i * A i * P i
    rw [mul_assoc (P i * A i), hp]
  have hWP (i : ι) : W * P i = B i := by
    rw [show W = ∑ j, B j from rfl, Finset.sum_mul, Finset.sum_eq_single i]
    · exact hBP i
    · intro j _ hji
      change P j * A j * P j * P i = 0
      rw [mul_assoc (P j * A j), horth j i hji, mul_zero]
    · simp
  have hBh (i : ι) : star (B i) * B i ≤ P i := by
    have hA : ‖A i‖ ≤ 1 := by
      simpa [A] using Polar.polarFactor_opNorm_le (X i).1
    have hmid : star (A i) * P i * A i ≤ star (A i) * A i := by
      simpa only [mul_one] using star_left_conjugate_le_conjugate (hP i).le_one (A i)
    have hbound := star_left_conjugate_le_conjugate hmid (P i)
    have hAP' : star (A i) * A i ≤ 1 := by
      apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mp
      rw [CStarRing.norm_star_mul_self]
      simpa only [one_mul] using mul_le_mul hA hA (norm_nonneg _) zero_le_one
    calc
      star (B i) * B i = star (P i) * (star (A i) * P i * A i) * P i := by
        simp only [B, star_mul, hs]
        calc
          _ = P i * (star (A i) * (P i * P i) * A i) * P i := by
            simp only [mul_assoc]
          _ = _ := by rw [hp]
      _ ≤ star (P i) * (star (A i) * A i) * P i := hbound
      _ ≤ P i := by
        simpa only [hs, mul_one, hp] using star_left_conjugate_le_conjugate hAP' (P i)
  have hW : ‖W‖ ≤ 1 := by
    have hWW : star W * W = ∑ i, star (B i) * B i := by
      change star (∑ i, B i) * W = _
      rw [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      calc
        star (B i) * W = star (B i) * (P i * W) := by
          have h := congrArg star (hPB i)
          rw [star_mul, hs] at h
          rw [← mul_assoc, h]
        _ = star (B i) * B i := by
          have h : P i * W = ∑ j, P i * B j := Finset.mul_sum ..
          rw [h, Finset.sum_eq_single i]
          · rw [hPB]
          · intro j _ hij
            change P i * (P j * A j * P j) = 0
            simp only [← mul_assoc, horth i j (Ne.symm hij), zero_mul]
          · simp
    have hle : star W * W ≤ 1 := calc
      star W * W = ∑ i, star (B i) * B i := hWW
      _ ≤ Q := Finset.sum_le_sum fun i _ => hBh i
      _ ≤ 1 := hQ.le_one
    have hnorm := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg W)).mpr hle
    rw [CStarRing.norm_star_mul_self] at hnorm
    apply nonneg_le_nonneg_of_sq_le_sq (R := ℝ) zero_le_one
    rw [one_mul]
    exact hnorm
  have hWblock (i : ι) :
      tracePairingLinearMap W (X i) = tracePairingLinearMap (B i) T := by
    rw [show X i = compress (P i) T from rfl, pairing_compress,
      mul_assoc, hWP, hPB]
  have hBtrace (i : ι) : (tracePairingLinearMap (B i) T).re = ‖X i‖ :=
    (congrArg Complex.re (pairing_compress (P i) (A i) T)).symm.trans (re_pairing_polar (X i))
  have htraceSum (Y : TraceClass H) :
      (tracePairingLinearMap W Y).re ≤ ‖Y‖ :=
    (Complex.re_le_norm _).trans ((norm_tracePairingLinearMap_apply_le W Y).trans
      (by simpa using mul_le_mul_of_nonneg_right hW (norm_nonneg Y)))
  have hsumPair : (tracePairingLinearMap W (∑ i, X i)).re = ∑ i, ‖X i‖ := by
    rw [map_sum]
    simp only [Complex.re_sum, hWblock, hBtrace]
  have hinputPair : (tracePairingLinearMap W T).re = ∑ i, ‖X i‖ := by
    change ((tracePairingLinear (∑ i, B i)) T).re = _
    simp only [map_sum, sum_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => hBtrace i
  change ‖∑ i, X i‖ = (∑ i, ‖X i‖) ∧ (∑ i, ‖X i‖) ≤ ‖T‖
  exact ⟨le_antisymm (norm_sum_le _ _) (hsumPair ▸ htraceSum _),
    hinputPair ▸ htraceSum T⟩

end TraceClassCompression
