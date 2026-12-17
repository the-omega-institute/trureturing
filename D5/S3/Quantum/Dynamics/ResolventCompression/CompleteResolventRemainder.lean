/- GID: D5/S3/Quantum/Dynamics/ResolventCompression/CompleteResolventRemainder
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/ResolventCompression/CompleteResolventRemainder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coisometric compression has a positive Gram remainder with a cubic gap bound. -/

import Mathlib.Algebra.Ring.Invertible
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

private def shiftedInverse {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (T : H →L[𝕜] H) (u : ℝ) : H →L[𝕜] H :=
  Ring.inverse (T + (RCLike.ofReal u : 𝕜) • 1)

private def compression {𝕜 H E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (F : H →L[𝕜] E) (T : H →L[𝕜] H) : E →L[𝕜] E :=
  F.comp (T.comp F.adjoint)

private def leakage {𝕜 H E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (F : H →L[𝕜] E) (S : H →L[𝕜] H) : E →L[𝕜] H :=
  (1 - F.adjoint.comp F).comp (S.comp F.adjoint)

private def coisometry {𝕜 H E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (F : H →L[𝕜] E) : Prop :=
  F.comp F.adjoint = 1

private def gram {𝕜 H E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (J : E →L[𝕜] H) (R : H →L[𝕜] H) : E →L[𝕜] E :=
  J.adjoint.comp (R.comp J)

private theorem inverse_data_of_lower
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (T : H →L[𝕜] H) (c : ℝ) (hc : 0 < c)
    (hT : (c : 𝕜) • (1 : H →L[𝕜] H) ≤ T) :
    T.IsPositive ∧ IsUnit T ∧ ‖Ring.inverse T‖ ≤ c⁻¹ := by
  have hdiff : (T - (c : 𝕜) • (1 : H →L[𝕜] H)).IsPositive := hT
  have hscalar : ((c : 𝕜) • (1 : H →L[𝕜] H)).IsPositive :=
    isPositive_one.smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc.le)
  have hpos : T.IsPositive := by
    simpa only [sub_add_cancel] using hdiff.add hscalar
  have hinner (x : H) : ‖x‖ ^ 2 * c ≤ ‖⟪T x, x⟫_𝕜‖ := by
    calc
      ‖x‖ ^ 2 * c = RCLike.re ⟪((c : 𝕜) • (1 : H →L[𝕜] H)) x, x⟫_𝕜 := by
        simp only [smul_apply, one_apply_eq_self, inner_smul_real_left, RCLike.smul_re, mul_comm]
        rw [norm_sq_eq_re_inner (𝕜 := 𝕜) x]
      _ ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
        simpa only [sub_apply, inner_sub_left, map_sub, sub_nonneg] using
          hdiff.re_inner_nonneg_left x
      _ ≤ ‖⟪T x, x⟫_𝕜‖ := RCLike.re_le_norm _
  have hunit := isUnit_of_forall_le_norm_inner_map T (c := ⟨c, hc.le⟩)
    (NNReal.coe_pos.mp hc) hinner
  refine ⟨hpos, hunit, opNorm_le_bound _ (inv_nonneg.mpr hc.le) ?_⟩
  intro x
  have hcancel : T.comp (Ring.inverse T) = 1 := Ring.mul_inverse_cancel T hunit
  have hanti := antilipschitz_of_forall_le_inner_map T (c := ⟨c, hc.le⟩) hc hinner
  have hbound := bound_of_antilipschitz T hanti (Ring.inverse T x)
  change ‖Ring.inverse T x‖ ≤ c⁻¹ * ‖T (Ring.inverse T x)‖ at hbound
  simpa only [← comp_apply, hcancel, one_apply_eq_self] using hbound

/-- The coisometric compression defect of a resolvent is a positive Gram operator.
The full and retained resolvent norms give the cubic gap bound. -/
theorem compressed_resolvent_gram_remainder
    {𝕜 : Type} {H E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (F : H →L[𝕜] E) (S : H →L[𝕜] H) (a u : ℝ)
    (hF : coisometry F) (hS : IsSelfAdjoint S) (ha : 0 < a)
    (hSa : (RCLike.ofReal a : 𝕜) • (1 : H →L[𝕜] H) ≤ S) (hu : 0 ≤ u) :
    let R := shiftedInverse S u
    let R_E := shiftedInverse (compression F S) u
    let C := leakage F S
    let J := C.comp R_E
    let D := compression F R - R_E
    D = gram J R ∧ 0 ≤ D ∧ ‖D‖ ≤ ‖C‖ ^ 2 / (a + u) ^ 3 := by
  change F.comp F.adjoint = 1 at hF
  intro R R_E C J D
  change D = J.adjoint.comp (R.comp J) ∧ 0 ≤ D ∧ ‖D‖ ≤ ‖C‖ ^ 2 / (a + u) ^ 3
  let Q := 1 - F.adjoint.comp F
  let T : H →L[𝕜] H := S + (u : 𝕜) • 1
  let A : E →L[𝕜] E := F.comp (S.comp F.adjoint) + (u : 𝕜) • 1
  have hA : A = F.comp (T.comp F.adjoint) := by
    simp only [A, T, add_comp, comp_add, smul_comp, comp_smul, one_def, id_comp]
    rw [hF]
    rfl
  have hgap : 0 < a + u := add_pos_of_pos_of_nonneg ha hu
  have hTfloor : ((a + u : ℝ) : 𝕜) • (1 : H →L[𝕜] H) ≤ T := by
    change (T - ((a + u : ℝ) : 𝕜) • (1 : H →L[𝕜] H)).IsPositive
    simpa only [T, RCLike.ofReal_add, add_smul, add_sub_add_right_eq_sub] using
      (show (S - (a : 𝕜) • (1 : H →L[𝕜] H)).IsPositive from hSa)
  have hAfloor : ((a + u : ℝ) : 𝕜) • (1 : E →L[𝕜] E) ≤ A := by
    change (A - ((a + u : ℝ) : 𝕜) • (1 : E →L[𝕜] E)).IsPositive
    have h := (show (T - ((a + u : ℝ) : 𝕜) • (1 : H →L[𝕜] H)).IsPositive from
      hTfloor).conj_adjoint F
    simpa only [comp_sub, sub_comp, comp_assoc, smul_comp, comp_smul, one_def, id_comp,
      hF, ← hA] using h
  obtain ⟨hTpos, hTunit, hRnorm⟩ := inverse_data_of_lower T (a + u) hgap hTfloor
  obtain ⟨hApos, hAunit, hR_Enorm⟩ := inverse_data_of_lower A (a + u) hgap hAfloor
  have hTR : T.comp R = 1 := Ring.mul_inverse_cancel T hTunit
  have hRT : R.comp T = 1 := Ring.inverse_mul_cancel T hTunit
  have hAR_E : A.comp R_E = 1 := Ring.mul_inverse_cancel A hAunit
  have hRadj : R.adjoint = R := hTpos.isSelfAdjoint.ringInverse.adjoint_eq
  have hR_Eadj : R_E.adjoint = R_E := hApos.isSelfAdjoint.ringInverse.adjoint_eq
  have hRpos : R.IsPositive := by
    simpa only [hRadj, comp_assoc, ← comp_assoc T R R, hTR, one_def, id_comp, comp_id] using
      hTpos.conj_adjoint R
  let L := F.adjoint.comp R_E
  have hFTL : F.comp (T.comp L) = 1 := by
    simpa only [L, comp_assoc, hA] using hAR_E
  have hQF : Q.comp F.adjoint = 0 := by
    simp only [Q, sub_comp, comp_assoc, hF, one_def, id_comp, comp_id, sub_self]
  have hJ : J = T.comp L - F.adjoint := by
    have hQTL : Q.comp (T.comp L) = J := by
      simp only [T, add_comp, smul_comp, comp_add, comp_smul, one_def, id_comp, L, comp_assoc,
        ← comp_assoc Q F.adjoint R_E, hQF, zero_comp, smul_zero, add_zero, J, C, leakage]
      rfl
    rw [← hQTL]
    simp only [Q, sub_comp, one_def, id_comp, comp_assoc, hFTL, comp_id]
  have hFJ : F.comp J = 0 := by rw [hJ, comp_sub, hFTL, hF, sub_self]
  have hJadjL : J.adjoint.comp L = 0 := by
    have h := congrArg ContinuousLinearMap.adjoint hFJ
    simp only [adjoint_comp, map_zero] at h
    simp only [L, ← comp_assoc, h, zero_comp]
  have hRJ : R.comp J = L - R.comp F.adjoint := by
    simp only [hJ, comp_sub, ← comp_assoc R T L, hRT, one_def, id_comp]
  have hTadj : T.adjoint = T := by
    simp only [T, map_add, map_smulₛₗ, RCLike.conj_ofReal, adjoint_one, hS.adjoint_eq]
  have hGram : D = J.adjoint.comp (R.comp J) := by
    rw [hRJ, comp_sub, hJadjL, hJ, map_sub, adjoint_comp, adjoint_adjoint,
      hTadj, sub_comp, comp_assoc, ← comp_assoc T R F.adjoint,
      hTR, one_def, id_comp]
    dsimp only [L]
    rw [adjoint_comp, adjoint_adjoint, hR_Eadj,
      comp_assoc, hF, one_def, comp_id, zero_sub, neg_sub]
    rfl
  refine ⟨hGram, ?_, ?_⟩
  · rw [hGram]
    exact nonneg_iff_isPositive.mpr (hRpos.adjoint_conj J)
  · have hJnorm : ‖J‖ ≤ ‖C‖ * (a + u)⁻¹ :=
      (C.opNorm_comp_le R_E).trans (mul_le_mul_of_nonneg_left hR_Enorm (norm_nonneg C))
    rw [hGram]
    calc
      _ ≤ ‖J‖ * (‖R‖ * ‖J‖) := by
        apply (J.adjoint.opNorm_comp_le _).trans
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_mul_of_nonneg_left (R.opNorm_comp_le J) (norm_nonneg J)
      _ ≤ (‖C‖ * (a + u)⁻¹) * ((a + u)⁻¹ * (‖C‖ * (a + u)⁻¹)) := by
        gcongr
        exact hRnorm
      _ = _ := by
        rw [div_eq_mul_inv, ← inv_pow]
        ring

end

end D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder
