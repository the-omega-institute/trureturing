/- GID: D5/S3/Quantum/Measurement/ScalarField/SignedPointerFeedback
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/ScalarField/SignedPointerFeedback
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A bounded donor-pointer feedback loop preserves the record and controls the single-pass error. -/

module

public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A retarded donor and pointer represented by a single bounded endomorphism. -/

public section

namespace SignedPointerFeedback

private theorem unique_donor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : E →L[ℝ] E) {η : ℝ} (hη : ‖K‖ ≤ η) (hsmall : η < 1) (c : E)
    {x y : E} (hx : x = c + K (K x)) (hy : y = c + K (K y)) : x = y := by
  have hη0 : 0 ≤ η := (norm_nonneg K).trans hη
  have hop (v : E) : ‖K v‖ ≤ η * ‖v‖ :=
    (K.le_opNorm v).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
  have hdiff : x - y = K (K (x - y)) := by
    rw [map_sub, map_sub]
    nth_rw 1 [hx, hy]
    abel
  have hbound : ‖x - y‖ ≤ η ^ 2 * ‖x - y‖ := by
    calc
      ‖x - y‖ = ‖K (K (x - y))‖ := congrArg norm hdiff
      _ ≤ η * ‖K (x - y)‖ := hop _
      _ ≤ η * (η * ‖x - y‖) := mul_le_mul_of_nonneg_left (hop _) hη0
      _ = η ^ 2 * ‖x - y‖ := by ring
  have hsq : η ^ 2 < 1 := by nlinarith [mul_nonneg hη0 (sub_nonneg.mpr hsmall.le)]
  have hzero : ‖x - y‖ = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne (norm_nonneg (x - y)) (Ne.symm hn)
    have hstrict := mul_lt_mul_of_pos_right hsq hpos
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- The two signed feedback systems have unique states. The single-pass error is cubic,
and the leading record cannot be removed by feedback. -/
theorem signed_pointer_feedback (η : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (K : E →L[ℝ] E) (c : E) (hη : ‖K‖ ≤ η) (hsmall : η < 1) :
    let cubicCoefficient := η ^ 3 / (1 - η ^ 2)
    ∃ C P : E,
      (∀ D Q : E, (D = c + K Q ∧ Q = K D) ↔ D = C ∧ Q = P) ∧
      (∀ D Q : E, (D = c - K Q ∧ Q = -(K D)) ↔ D = C ∧ Q = -P) ∧
      ‖P - K c‖ ≤ cubicCoefficient * ‖c‖ ∧ ‖K c‖ / (1 + η ^ 2) ≤ ‖P‖ := by
  have hη0 : 0 ≤ η := (norm_nonneg K).trans hη
  have hsq : η ^ 2 < 1 := by nlinarith [mul_nonneg hη0 (sub_nonneg.mpr hsmall.le)]
  have hop (v : E) : ‖K v‖ ≤ η * ‖v‖ :=
    (K.le_opNorm v).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
  have hK : ‖K * K‖ < 1 := calc
    ‖K * K‖ ≤ ‖K‖ * ‖K‖ := norm_mul_le _ _
    _ ≤ η * η := mul_le_mul hη hη (norm_nonneg K) hη0
    _ = η ^ 2 := by ring
    _ < 1 := hsq
  let U := Units.oneSub (K * K) hK
  let C := (↑(U⁻¹) : E →L[ℝ] E) c
  let P := K C
  have hUc : ((1 - K * K : E →L[ℝ] E) * ↑(U⁻¹)) c = c := by
    change ((↑U : E →L[ℝ] E) * ↑(U⁻¹)) c = c
    rw [Units.mul_inv]
    rfl
  have hC : C = c + K (K C) := by
    change C - K (K C) = c at hUc
    exact sub_eq_iff_eq_add.mp hUc
  have htwo (v : E) : ‖K (K v)‖ ≤ η ^ 2 * ‖v‖ := calc
    ‖K (K v)‖ ≤ η * ‖K v‖ := hop _
    _ ≤ η * (η * ‖v‖) := mul_le_mul_of_nonneg_left (hop _) hη0
    _ = η ^ 2 * ‖v‖ := by ring
  have hrec : P - K c = K (K P) := by
    change K C - K c = K (K P)
    have hdelta : C - c = K (K C) := by
      nth_rw 1 [hC]
      abel
    rw [← map_sub, hdelta]
  refine ⟨C, P, ?_, ?_, ?_, ?_⟩
  · intro D Q
    constructor
    · rintro ⟨hD, hQ⟩
      have hD' : D = c + K (K D) := by simpa only [hQ] using hD
      have hDC := unique_donor K hη hsmall c hD' hC
      exact ⟨hDC, by simpa [P, hDC] using hQ⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hC, rfl⟩
  · intro D Q
    constructor
    · rintro ⟨hD, hQ⟩
      have hD' : D = c + K (K D) := by
        simpa only [hQ, map_neg, sub_neg_eq_add] using hD
      have hDC := unique_donor K hη hsmall c hD' hC
      exact ⟨hDC, by simpa [P, hDC] using hQ⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by simpa only [P, map_neg, sub_neg_eq_add] using hC, rfl⟩
  · have hCbound : ‖C‖ ≤ ‖c‖ / (1 - η ^ 2) := by
      have ht := (norm_add_le c (K (K C))).trans (add_le_add_right (htwo C) _)
      rw [← hC] at ht
      apply (le_div_iff₀ (sub_pos.mpr hsq)).2
      linarith
    change ‖P - K c‖ ≤ η ^ 3 / (1 - η ^ 2) * ‖c‖
    rw [hrec]
    calc
      ‖K (K P)‖ ≤ η ^ 2 * ‖P‖ := htwo P
      _ ≤ η ^ 2 * (η * ‖C‖) := mul_le_mul_of_nonneg_left (hop C) (sq_nonneg _)
      _ = η ^ 3 * ‖C‖ := by ring
      _ ≤ η ^ 3 * (‖c‖ / (1 - η ^ 2)) :=
        mul_le_mul_of_nonneg_left hCbound (pow_nonneg hη0 _)
      _ = _ := by ring
  · have hexpr : K c = P - K (K P) := by
      rw [← hrec, sub_sub_cancel]
    apply (div_le_iff₀ (by positivity : 0 < 1 + η ^ 2)).2
    calc
      ‖K c‖ = ‖P - K (K P)‖ := congrArg norm hexpr
      _ ≤ ‖P‖ + ‖K (K P)‖ := norm_sub_le _ _
      _ ≤ ‖P‖ + η ^ 2 * ‖P‖ := add_le_add_right (htwo P) _
      _ = ‖P‖ * (1 + η ^ 2) := by ring

end SignedPointerFeedback
