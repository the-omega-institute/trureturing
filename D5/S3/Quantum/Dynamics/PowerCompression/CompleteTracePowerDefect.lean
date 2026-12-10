/- GID: D5/S3/Quantum/Dynamics/PowerCompression/CompleteTracePowerDefect
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PowerCompression/CompleteTracePowerDefect
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The squared crossing norm bounds the trace norm of the corner power defect. -/

import D5.S3.Quantum.Analysis.TraceClass.Banach
import D5.S3.Quantum.Analysis.TraceClass.IdealNorm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Dynamics.PowerCompression.CompleteTracePowerDefect

open HilbertSchmidt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The trace-class defect of compressing powers of a self-adjoint contraction is controlled by
the Hilbert–Schmidt crossing. The rightmost projection implements the corner identity at order zero. -/
theorem compressed_power_defect_traceNorm_le
    (P S : H →L[ℂ] H) (hP : IsStarProjection P) (hS : IsSelfAdjoint S)
    (hS_norm : ‖S‖ ≤ 1) {w : Set H} (b : HilbertBasis w ℂ H)
    (hC : IsHilbertSchmidt ((1 - P) * S * P)) (n : ℕ) :
    let D := P * S ^ n * P - (P * S * P) ^ n * P
    ∃ hD : IsTraceClass D,
      traceNorm D hD ≤ (n.choose 2 : ℝ) * ∑' i : w, ‖((1 - P) * S * P) (b i)‖ ^ 2 := by
  let B := P * S * P
  let C := (1 - P) * S * P
  let A := ∑' i : w, ‖C (b i)‖ ^ 2
  let T (k : ℕ) := star C * S ^ k * P
  let U (k : ℕ) := star C * S ^ k * C
  let D (k : ℕ) := P * S ^ k * P - B ^ k * P
  change ∃ hD : IsTraceClass (D n), traceNorm (D n) hD ≤ (n.choose 2 : ℝ) * A
  have hPP : P * P = P := hP.isIdempotentElem
  have hPB : P * B = B := by simp only [B, ← mul_assoc, hPP]
  have hBP : B * P = B := by simp only [B, mul_assoc, hPP]
  have hSP : S * P = B + C := by
    simp only [B, C, sub_mul, one_mul]
    abel
  have hCstar : star C = P * S * (1 - P) := by
    simp only [C, star_mul, star_sub, star_one, hP.isSelfAdjoint.star_eq, hS.star_eq, mul_assoc]
  have hPS : P * S = B + star C := by
    simp only [B, hCstar, mul_sub, mul_one]
    abel
  have hT_zero : T 0 = 0 := by
    simp only [T, pow_zero, hCstar, mul_assoc, one_mul, hP.one_sub_mul_self, mul_zero]
  have hT_succ (k : ℕ) : T (k + 1) = T k * B + U k := by
    calc
      T (k + 1) = (star C * S ^ k) * (S * P) := by simp only [T, pow_succ, mul_assoc]
      _ = T k * B + U k := by simp only [hSP, T, U, mul_add, mul_assoc, hPB]
  have hD_zero : D 0 = 0 := by simp only [D, pow_zero, mul_one, one_mul, hPP, sub_self]
  have hD_succ (k : ℕ) : D (k + 1) = B * D k + T k := by
    calc
      D (k + 1) = (B + star C) * (S ^ k * P) - B * (B ^ k * P) := by
        simp only [D, pow_succ' S, pow_succ' B, ← mul_assoc, ← hPS]
      _ = B * D k + T k := by
        simp only [D, T, add_mul, mul_sub, mul_assoc, ← mul_assoc B P, hBP, add_sub_right_comm]
  have hP_norm : ‖P‖ ≤ 1 := hP.norm_le P
  have hOne : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have contract_mul {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
    (mul_le_of_le_one_left hb₀ ha).trans hb
  have hB_norm : ‖B‖ ≤ 1 := by
    calc
      ‖B‖ ≤ (‖P‖ * ‖S‖) * ‖P‖ := by
        exact (norm_mul_le (P * S) P).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le P S) (norm_nonneg P))
      _ ≤ 1 := contract_mul (contract_mul hP_norm (norm_nonneg S) hS_norm)
        (norm_nonneg P) hP_norm
  have hS_pow_norm (k : ℕ) : ‖S ^ k‖ ≤ 1 := by
    induction k with
    | zero => simpa only [pow_zero] using hOne
    | succ k ih =>
        rw [pow_succ]
        exact (norm_mul_le (S ^ k) S).trans (contract_mul ih (norm_nonneg S) hS_norm)
  have hA : 0 ≤ A := tsum_nonneg fun i => sq_nonneg ‖C (b i)‖
  have hstar : IsHilbertSchmidt (star C) := isHilbertSchmidt_star hC
  have hstar_sum : (∑' i : w, ‖(star C) (b i)‖ ^ 2) = A :=
    (hasSum_norm_sq_apply_eq_adjoint b b (summable_norm_sq_apply_of_hilbertBasis w b hC)).tsum_eq
  have hU (k : ℕ) : ∃ h : IsTraceClass (U k), traceNorm (U k) h ≤ A := by
    have hfactor : IsHilbertSchmidt (star C * S ^ k) := isHilbertSchmidt_mul_right hstar
    refine ⟨isTraceClass_mul_of_isHilbertSchmidt hfactor hC, ?_⟩
    have hsquares := tsum_norm_sq_mul_right_le_of_opNorm_le_one (hS_pow_norm k) hstar b
    rw [hstar_sum] at hsquares
    calc
      traceNorm (U k) _ ≤ Real.sqrt (∑' i : w, ‖(star C * S ^ k) (b i)‖ ^ 2) * Real.sqrt A :=
        traceNorm_mul_le_of_isHilbertSchmidt hfactor hC _ b
      _ ≤ Real.sqrt A * Real.sqrt A :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsquares) (Real.sqrt_nonneg A)
      _ = A := Real.mul_self_sqrt hA
  have hT (k : ℕ) : ∃ h : IsTraceClass (T k), traceNorm (T k) h ≤ (k : ℝ) * A := by
    induction k with
    | zero =>
        rw [hT_zero]
        exact ⟨isTraceClass_zero, by simp [traceNorm_zero]⟩
    | succ k ih =>
        obtain ⟨hTk, hTk_bound⟩ := ih
        obtain ⟨hUk, hUk_bound⟩ := hU k
        rw [hT_succ]
        have hprod : IsTraceClass (T k * B) := by
          simpa only [one_mul] using isTraceClass_mul_mul (A := 1) (B := B) hTk
        refine ⟨isTraceClass_add hprod hUk, ?_⟩
        have hprod_bound : traceNorm (T k * B) hprod ≤
            ‖(1 : H →L[ℂ] H)‖ * traceNorm (T k) hTk * ‖B‖ := by
          simpa only [one_mul] using
            (traceNorm_mul_mul_le (A := 1) (B := B) hTk
              (isTraceClass_mul_mul (A := 1) (B := B) hTk))
        calc
          _ ≤ traceNorm (T k * B) hprod + traceNorm (U k) hUk :=
            traceNorm_add_le hprod hUk _
          _ ≤ traceNorm (T k) hTk + A :=
            add_le_add
              ((hprod_bound.trans (mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_left (traceNorm_nonneg _ _) hOne) (norm_nonneg B))).trans
                (mul_le_of_le_one_right (traceNorm_nonneg _ _) hB_norm)) hUk_bound
          _ ≤ (k : ℝ) * A + A := add_le_add hTk_bound le_rfl
          _ = ((k + 1 : ℕ) : ℝ) * A := by rw [Nat.cast_succ, add_mul, one_mul]
  induction n with
  | zero =>
      rw [hD_zero]
      exact ⟨isTraceClass_zero, by simp [traceNorm_zero]⟩
  | succ n ih =>
      obtain ⟨hDn, hDn_bound⟩ := ih
      obtain ⟨hTn, hTn_bound⟩ := hT n
      rw [hD_succ]
      have hprod : IsTraceClass (B * D n) := by
        simpa only [mul_one] using isTraceClass_mul_mul (A := B) (B := 1) hDn
      refine ⟨isTraceClass_add hprod hTn, ?_⟩
      have hprod_bound : traceNorm (B * D n) hprod ≤
          ‖B‖ * traceNorm (D n) hDn * ‖(1 : H →L[ℂ] H)‖ := by
        simpa only [mul_one] using
          (traceNorm_mul_mul_le (A := B) (B := 1) hDn
            (isTraceClass_mul_mul (A := B) (B := 1) hDn))
      calc
        _ ≤ traceNorm (B * D n) hprod + traceNorm (T n) hTn :=
          traceNorm_add_le hprod hTn _
        _ ≤ traceNorm (D n) hDn + (n : ℝ) * A :=
          add_le_add
            ((hprod_bound.trans (mul_le_of_le_one_right
              (mul_nonneg (norm_nonneg B) (traceNorm_nonneg _ _)) hOne)).trans
              (mul_le_of_le_one_left (traceNorm_nonneg _ _) hB_norm)) hTn_bound
        _ ≤ (n.choose 2 : ℝ) * A + (n : ℝ) * A := add_le_add hDn_bound le_rfl
        _ = ((n + 1).choose 2 : ℝ) * A := by
          rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, Nat.cast_add, add_mul, add_comm]

end D5.S3.Quantum.Dynamics.PowerCompression.CompleteTracePowerDefect
