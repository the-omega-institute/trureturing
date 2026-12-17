/- GID: D5/S3/Quantum/Analysis/TraceClass/LocalizedPowerDifference
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/TraceClass/LocalizedPowerDifference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace-norm bounds for right-localized differences of contraction powers. -/

module

public import D5.S3.Quantum.Analysis.TraceClass.Banach
public import Mathlib.Data.Nat.Choose.Basic

/-! # Right-localized differences of contraction powers -/

set_option autoImplicit false

public section

namespace TraceClass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem traceNorm_mul_left_bound (B : H →L[ℂ] H) {A : H →L[ℂ] H}
    (hA : IsTraceClass A) :
    ∃ h : IsTraceClass (B * A), traceNorm (B * A) h ≤ ‖B‖ * traceNorm A hA := by
  have h : IsTraceClass (B * A) :=
    by simpa only [mul_one] using isTraceClass_mul_mul (A := B) (B := 1) hA
  refine ⟨h, ?_⟩
  have h' : IsTraceClass (B * A * 1) := isTraceClass_mul_mul hA
  have hbound := traceNorm_mul_mul_le hA h'
  simp only [mul_one] at hbound
  exact hbound.trans (mul_le_of_le_one_right
    (mul_nonneg (norm_nonneg _) (traceNorm_nonneg _ _)) ContinuousLinearMap.norm_id_le)

private theorem traceNorm_mul_right_contraction {B A : H →L[ℂ] H}
    (hB : ‖B‖ ≤ 1) (hA : IsTraceClass A) :
    ∃ h : IsTraceClass (A * B), traceNorm (A * B) h ≤ traceNorm A hA := by
  have h : IsTraceClass (A * B) :=
    by simpa only [one_mul] using isTraceClass_mul_mul (A := 1) (B := B) hA
  refine ⟨h, ?_⟩
  have h' : IsTraceClass (1 * A * B) := isTraceClass_mul_mul hA
  have hbound := traceNorm_mul_mul_le hA h'
  simp only [one_mul] at hbound
  calc
    _ ≤ ‖(1 : H →L[ℂ] H)‖ * traceNorm A hA * ‖B‖ := hbound
    _ ≤ 1 * traceNorm A hA * 1 :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (traceNorm_nonneg _ _))
        hB (norm_nonneg _) (mul_nonneg zero_le_one (traceNorm_nonneg _ _))
    _ = _ := by simp

set_option maxHeartbeats 400000 in
/-- Right localization preserves trace class for differences of contraction powers
when the localized first difference and the commutator with the right-hand contraction
are trace class. -/
theorem traceNorm_localized_power_difference_le
    (S T W : H →L[ℂ] H) (hS : ‖S‖ ≤ 1) (hT : ‖T‖ ≤ 1)
    (hA : IsTraceClass ((S - T) * W)) (hC : IsTraceClass (T * W - W * T)) (n : ℕ) :
    ∃ hD : IsTraceClass ((S ^ n - T ^ n) * W),
      traceNorm ((S ^ n - T ^ n) * W) hD ≤
        (n : ℝ) * traceNorm ((S - T) * W) hA +
          (n.choose 2 : ℝ) * ‖S - T‖ * traceNorm (T * W - W * T) hC := by
  let A := (S - T) * W
  let C (k : ℕ) := T ^ k * W - W * T ^ k
  let D (k : ℕ) := (S ^ k - T ^ k) * W
  have hPower (k : ℕ) : ‖T ^ k‖ ≤ 1 := by
    cases k with
    | zero =>
        rw [pow_zero]
        exact ContinuousLinearMap.norm_id_le
    | succ k =>
        calc
          ‖T ^ (k + 1)‖ ≤ ‖T‖ ^ (k + 1) := norm_pow_le' T (Nat.succ_pos k)
          _ ≤ 1 ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg T) hT _
          _ = 1 := one_pow _
  have estimates (k : ℕ) :
      (∃ hc : IsTraceClass (C k),
        traceNorm (C k) hc ≤ (k : ℝ) * traceNorm (T * W - W * T) hC) ∧
      (∃ hd : IsTraceClass (D k),
        traceNorm (D k) hd ≤ (k : ℝ) * traceNorm A hA +
          (k.choose 2 : ℝ) * ‖S - T‖ * traceNorm (T * W - W * T) hC) := by
    induction k with
    | zero =>
        simp [C, D, traceNorm_zero, isTraceClass_zero]
    | succ k ih =>
        obtain ⟨⟨hc, hc_le⟩, ⟨hd, hd_le⟩⟩ := ih
        have hComm : C (k + 1) = T * C k + (T * W - W * T) * T ^ k := by
          simp only [C, pow_succ']
          noncomm_ring
        have hDiff : D (k + 1) = S * D k + A * T ^ k + (S - T) * C k := by
          simp only [D, A, C, pow_succ']
          noncomm_ring
        constructor
        · rw [hComm]
          obtain ⟨hLeft, hLeft_le⟩ := traceNorm_mul_left_bound T hc
          obtain ⟨hRight, hRight_le⟩ := traceNorm_mul_right_contraction (hPower k) hC
          refine ⟨isTraceClass_add hLeft hRight, ?_⟩
          calc
            _ ≤ traceNorm (T * C k) hLeft + traceNorm ((T * W - W * T) * T ^ k) hRight :=
              traceNorm_add_le hLeft hRight _
            _ ≤ (k : ℝ) * traceNorm (T * W - W * T) hC +
                traceNorm (T * W - W * T) hC := by
              exact add_le_add
                ((hLeft_le.trans (mul_le_of_le_one_left (traceNorm_nonneg _ _) hT)).trans hc_le)
                hRight_le
            _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]
        · rw [hDiff]
          obtain ⟨hLeft, hLeft_le⟩ := traceNorm_mul_left_bound S hd
          obtain ⟨hRight, hRight_le⟩ := traceNorm_mul_right_contraction (hPower k) hA
          obtain ⟨hError, hError_le⟩ := traceNorm_mul_left_bound (S - T) hc
          have hSum := isTraceClass_add hLeft hRight
          refine ⟨isTraceClass_add hSum hError, ?_⟩
          calc
            _ ≤ (traceNorm (S * D k) hLeft + traceNorm (A * T ^ k) hRight) +
                traceNorm ((S - T) * C k) hError :=
              (traceNorm_add_le hSum hError _).trans
                (add_le_add (traceNorm_add_le hLeft hRight hSum) le_rfl)
            _ ≤ ((k : ℝ) * traceNorm A hA +
                  (k.choose 2 : ℝ) * ‖S - T‖ * traceNorm (T * W - W * T) hC) +
                traceNorm A hA + ‖S - T‖ * ((k : ℝ) * traceNorm (T * W - W * T) hC) := by
              exact add_le_add
                (add_le_add
                  ((hLeft_le.trans (mul_le_of_le_one_left (traceNorm_nonneg _ _) hS)).trans hd_le)
                  hRight_le)
                (hError_le.trans (mul_le_mul_of_nonneg_left hc_le (norm_nonneg _)))
            _ = _ := by
              simp only [Nat.choose_succ_succ k 1, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
              ring
  exact (estimates n).2

end TraceClass
