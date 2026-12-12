/- GID: D5/S3/Quantum/Dynamics/ResolventCompression/LocalizedResolventTraceNorm
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/ResolventCompression/LocalizedResolventTraceNorm
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The right-localized resolvent defect factors through a trace-class commutator. -/

import D5.S3.Quantum.Analysis.TraceClass.IdealNorm
import Mathlib.Tactic.GCongr

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Dynamics.ResolventCompression.LocalizedResolventTraceNorm

open ContinuousLinearMap
open scoped InnerProductSpace

private theorem shifted_inverse_data
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (hB : B.IsPositive) (t : ℝ) (ht : 0 < t) :
    let T := B + (t : ℂ) • 1
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ t⁻¹ := by
  intro T
  have hinner (x : H) : ‖x‖ ^ 2 * t ≤ ‖⟪T x, x⟫_ℂ‖ := by
    calc
      ‖x‖ ^ 2 * t = RCLike.re ⟪(((RCLike.ofReal t : ℂ) • 1 : H →L[ℂ] H) x), x⟫_ℂ := by
        simp only [smul_apply, one_apply_eq_self, inner_smul_real_left, RCLike.smul_re, mul_comm]
        rw [norm_sq_eq_re_inner (𝕜 := ℂ) x]
      _ ≤ RCLike.re ⟪T x, x⟫_ℂ := by
        simp only [T, add_apply, inner_add_left, map_add]
        exact le_add_of_nonneg_left (hB.re_inner_nonneg_left x)
      _ ≤ ‖⟪T x, x⟫_ℂ‖ := RCLike.re_le_norm _
  have hunit := isUnit_of_forall_le_norm_inner_map T (c := ⟨t, ht.le⟩) ht hinner
  refine ⟨hunit, opNorm_le_bound _ (inv_nonneg.mpr ht.le) fun x => ?_⟩
  have hanti := antilipschitz_of_forall_le_inner_map T (c := ⟨t, ht.le⟩) ht hinner
  have hbound := bound_of_antilipschitz T hanti (Ring.inverse T x)
  change ‖Ring.inverse T x‖ ≤ t⁻¹ * ‖T (Ring.inverse T x)‖ at hbound
  have hcancel : T.comp (Ring.inverse T) = 1 := Ring.mul_inverse_cancel T hunit
  simpa only [← comp_apply, hcancel, one_apply_eq_self] using hbound

/-- A trace-class right-projected commutator controls the right-localized
compression defect of the positive resolvent. -/
theorem localized_resolvent_trace_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K P W : H →L[ℂ] H) (t : ℝ)
    (hK : K.IsPositive) (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (hW : W = P * W * P) (ht : 0 < t) :
    let J := (K * W - W * K) * P
    ∀ hJ : IsTraceClass J,
      let R := Ring.inverse (K + (t : ℂ) • 1)
      let S := Ring.inverse (P * K * P + (t : ℂ) • 1)
      let D := P * (R - S) * P
      D * W = (S * P - P * R) * J * S ∧
        ∃ hDW : IsTraceClass (D * W),
          traceNorm (D * W) hDW ≤ ‖P * K * (1 - P)‖ * (t ^ 3)⁻¹ * traceNorm J hJ := by
  intro J hJ R S D
  let T := K + (t : ℂ) • (1 : H →L[ℂ] H)
  let A := P * K * P + (t : ℂ) • (1 : H →L[ℂ] H)
  let C := P * K * (1 - P)
  have hPKP : (P * K * P).IsPositive := by
    simpa only [ContinuousLinearMap.mul_def, hP.adjoint_eq, comp_assoc]
      using hK.conj_adjoint P
  obtain ⟨hT, hR⟩ : IsUnit T ∧ ‖R‖ ≤ t⁻¹ := shifted_inverse_data K hK t ht
  obtain ⟨hA, hS⟩ : IsUnit A ∧ ‖S‖ ≤ t⁻¹ := shifted_inverse_data (P * K * P) hPKP t ht
  have hTR : T * R = 1 := Ring.mul_inverse_cancel T hT
  have hRT : R * T = 1 := Ring.inverse_mul_cancel T hT
  have hAS : A * S = 1 := Ring.mul_inverse_cancel A hA
  have hSA : S * A = 1 := Ring.inverse_mul_cancel A hA
  have hPW : P * W = W := calc
    P * W = P * (P * W * P) := congrArg (P * ·) hW
    _ = P * W * P := by rw [← mul_assoc P (P * W) P, ← mul_assoc P P W, hPP]
    _ = W := hW.symm
  have hWP : W * P = W := calc
    W * P = P * W * P * P := congrArg (· * P) hW
    _ = P * W * P := by rw [mul_assoc (P * W), hPP]
    _ = W := hW.symm
  have hPA : P * A = A * P := by
    simp only [A, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [← mul_assoc P (P * K) P, ← mul_assoc P P K, hPP, mul_assoc (P * K), hPP]
  have hSP : S * P = P * S := calc
    S * P = S * (P * A) * S := by rw [mul_assoc S, mul_assoc P, hAS, mul_one]
    _ = P * S := by rw [hPA, ← mul_assoc S, hSA, one_mul]
  have hWA : W * A = W * K * P + (t : ℂ) • W := by
    simp only [A, mul_add, ← mul_assoc, hWP, mul_smul_comm, mul_one]
  have hAT : A * W = P * (T * W) := by
    simp only [A, T, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc, hPW]
  have hJexpand : J = T * W - W * A := by
    change (K * W - W * K) * P = _
    simp only [T, hWA, add_mul, smul_mul_assoc, one_mul, sub_mul, mul_assoc, hWP,
      add_sub_add_right_eq_sub]
  have hleft : S * P * J * S = W * S - S * W := by
    simp only [hJexpand, mul_sub, sub_mul]
    rw [mul_assoc S P (T * W), ← hAT, ← mul_assoc S A, hSA, one_mul,
      ← mul_assoc (S * P) W A, mul_assoc (S * P * W) A S, hAS, mul_one,
      mul_assoc S P W, hPW]
  have hright : P * R * J * S = W * S - P * R * W := by
    simp only [hJexpand, mul_sub, sub_mul]
    rw [← mul_assoc (P * R) T W, mul_assoc P R T, hRT, mul_one, hPW,
      ← mul_assoc (P * R) W A, mul_assoc (P * R * W) A S, hAS, mul_one]
  have hfactor : D * W = (S * P - P * R) * J * S := by
    change (P * (R - S) * P) * W = _
    rw [sub_mul, sub_mul, hleft, hright, mul_assoc (P * (R - S)) P W, hPW,
      mul_sub, sub_mul, ← hSP, mul_assoc S P W, hPW]
    abel
  have hcross : P * T - A * P = C := by
    simp only [T, A, C, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      mul_assoc, hPP, add_sub_add_right_eq_sub, mul_sub]
  have hgap : S * P - P * R = S * C * R := calc
    _ = (S * P * T - S * A * P) * R := by
      rw [sub_mul, mul_assoc (S * P), hTR, mul_one, hSA, one_mul]
    _ = S * C * R := by rw [mul_assoc S P T, mul_assoc S A P, ← mul_sub, hcross]
  have hnorm : ‖S * P - P * R‖ ≤ t⁻¹ * ‖C‖ * t⁻¹ := by
    rw [hgap]
    calc
      ‖S * C * R‖ ≤ (‖S‖ * ‖C‖) * ‖R‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ t⁻¹ * ‖C‖ * t⁻¹ := by gcongr
  have hm : IsTraceClass ((S * P - P * R) * J * S) := isTraceClass_mul_mul hJ
  have hDW : IsTraceClass (D * W) := hfactor.symm ▸ hm
  refine ⟨hfactor, hDW, ?_⟩
  calc
    traceNorm (D * W) hDW = traceNorm ((S * P - P * R) * J * S) hm := by
      congr 1
    _ ≤ ‖S * P - P * R‖ * traceNorm J hJ * ‖S‖ := traceNorm_mul_mul_le hJ hm
    _ ≤ (t⁻¹ * ‖C‖ * t⁻¹) * traceNorm J hJ * t⁻¹ := by
      have := traceNorm_nonneg J hJ
      gcongr
    _ = _ := by rw [← inv_pow]; ring

end D5.S3.Quantum.Dynamics.ResolventCompression.LocalizedResolventTraceNorm
