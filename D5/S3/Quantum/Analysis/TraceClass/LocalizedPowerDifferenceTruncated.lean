/- GID: D5/S3/Quantum/Analysis/TraceClass/LocalizedPowerDifferenceTruncated
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/TraceClass/LocalizedPowerDifferenceTruncated
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Truncated trace-norm estimate for right-localized contraction powers. -/

import D5.S3.Quantum.Analysis.TraceClass.Banach
import D5.S3.Quantum.Analysis.TrotterProduct

/-! # Truncated trace-norm bound for right-localized contraction powers -/

set_option autoImplicit false

namespace TraceClass

open scoped BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The commutator contribution to a right-localized power difference is bounded
using the smaller of the contraction bound and the ordinary perturbation bound
at each exponent. -/
theorem traceNorm_localized_power_difference_truncated_le
    (S T W : H →L[ℂ] H) (hS : ‖S‖ ≤ 1) (hT : ‖T‖ ≤ 1)
    (hD : IsTraceClass ((S - T) * W)) (hC : IsTraceClass (T * W - W * T)) (n : ℕ) :
    ∃ hE : IsTraceClass ((S ^ n - T ^ n) * W),
      traceNorm ((S ^ n - T ^ n) * W) hE ≤
        (n : ℝ) * traceNorm ((S - T) * W) hD +
          (∑ i ∈ Finset.range n, min 2 ((i : ℝ) * ‖S - T‖)) * traceNorm (T * W - W * T) hC := by
  let D := (S - T) * W
  let C := T * W - W * T
  let E (k : ℕ) := (S ^ k - T ^ k) * W
  let coefficient (k : ℕ) := min 2 ((k : ℝ) * ‖S - T‖)
  have contraction_pow (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) (k : ℕ) : ‖A ^ k‖ ≤ 1 := by
    induction k with
    | zero =>
        rw [pow_zero]
        exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
        rw [pow_succ]
        exact (norm_mul_le _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hA).trans ih)
  have power_difference (k : ℕ) : ‖S ^ k - T ^ k‖ ≤ coefficient k := by
    apply le_min
    · exact (norm_sub_le _ _).trans (by linarith [contraction_pow S hS k, contraction_pow T hT k])
    · rcases subsingleton_or_nontrivial H with hH | hH
      · have hzero : S ^ k - T ^ k = 0 := by
          ext x
          exact Subsingleton.elim _ _
        rw [hzero, norm_zero]
        positivity
      · simpa using NormedSpace.norm_pow_sub_pow_le_of_norm_le (C := 1) le_rfl hS hT k
  have left_bound (A : H →L[ℂ] H) {B : H →L[ℂ] H} (hB : IsTraceClass B) :
      ∃ hAB : IsTraceClass (A * B), traceNorm (A * B) hAB ≤ ‖A‖ * traceNorm B hB := by
    have h := isTraceClass_mul_mul (A := A) (B := 1) hB
    have hAB : IsTraceClass (A * B) := by simpa only [mul_one] using h
    refine ⟨hAB, ?_⟩
    have hbound := traceNorm_mul_mul_le hB h
    simp only [mul_one] at hbound
    exact hbound.trans (mul_le_of_le_one_right
      (mul_nonneg (norm_nonneg _) (traceNorm_nonneg _ _)) ContinuousLinearMap.norm_id_le)
  change ∃ hE : IsTraceClass (E n), traceNorm (E n) hE ≤
    (n : ℝ) * traceNorm D hD + (∑ i ∈ Finset.range n, coefficient i) * traceNorm C hC
  induction n with
  | zero =>
      simp [E, traceNorm_zero, isTraceClass_zero]
  | succ k ih =>
      obtain ⟨hE, hE_le⟩ := ih
      have step : E (k + 1) = E k * T + S ^ k * D + (S ^ k - T ^ k) * C := by
        simp only [E, D, C, pow_succ]
        noncomm_ring
      rw [step]
      have hRight := isTraceClass_mul_mul (A := 1) (B := T) hE
      have hET : IsTraceClass (E k * T) := by simpa only [one_mul] using hRight
      have hET_le : traceNorm (E k * T) hET ≤ traceNorm (E k) hE := by
        have hbound := traceNorm_mul_mul_le hE hRight
        simp only [one_mul] at hbound
        exact hbound.trans ((mul_le_of_le_one_right
          (mul_nonneg (norm_nonneg _) (traceNorm_nonneg _ _)) hT).trans
          (mul_le_of_le_one_left (traceNorm_nonneg _ _) ContinuousLinearMap.norm_id_le))
      obtain ⟨hSD, hSD_le⟩ := left_bound (S ^ k) hD
      obtain ⟨hDiffC, hDiffC_le⟩ := left_bound (S ^ k - T ^ k) hC
      have hSum := isTraceClass_add hET hSD
      refine ⟨isTraceClass_add hSum hDiffC, ?_⟩
      calc
        _ ≤ (traceNorm (E k * T) hET + traceNorm (S ^ k * D) hSD) +
            traceNorm ((S ^ k - T ^ k) * C) hDiffC :=
          (traceNorm_add_le hSum hDiffC _).trans
            (add_le_add (traceNorm_add_le hET hSD hSum) le_rfl)
        _ ≤ ((k : ℝ) * traceNorm D hD + (∑ i ∈ Finset.range k, coefficient i) * traceNorm C hC) +
            traceNorm D hD + coefficient k * traceNorm C hC :=
          add_le_add
            (add_le_add (hET_le.trans hE_le)
              (hSD_le.trans (mul_le_of_le_one_left (traceNorm_nonneg _ _) (contraction_pow S hS k))))
            (hDiffC_le.trans (mul_le_mul_of_nonneg_right (power_difference k) (traceNorm_nonneg _ _)))
        _ = _ := by
          rw [Finset.sum_range_succ, Nat.cast_succ]
          ring

end TraceClass
