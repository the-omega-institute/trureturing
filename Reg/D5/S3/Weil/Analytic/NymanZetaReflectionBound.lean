import D5.S3.Weil.Analytic.NymanZetaReflectionBound
import D5.S3.Weil.Mertens.Cryptids.VonMangoldtCount.Foundation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The uniform reflection bound observes the norm at the right-hand zeta argument. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Analytic.NymanZetaReflectionBound

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Analytic.NymanZetaReflectionBound (zeta_reflection_norm_le)
open LeanInformationAudit Complex

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ z => ‖riemannZeta z‖) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∃ K : ℝ, 0 < K ∧ ∀ e t : ℝ, 0 ≤ e → e ≤ 1 / 4 →
    ‖riemannZeta (((1 / 2 - e : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      K * (1 + |t|) ^ e * R.readout () () (((1 / 2 + e : ℝ) : ℂ) + (t : ℂ) * I)

private theorem zeta_midpoint_ne_zero : riemannZeta (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have hlow :=
    ConjectureMachines.Semantics.Riemann.VonMangoldtCount.six_lt_abs_im_of_riemannZeta_eq_zero_of_re_eq_half
      (by norm_num) h
  norm_num at hlow

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨K, _, h⟩
  have hmid := h 0 0 le_rfl (by norm_num)
  have hnorm : ‖riemannZeta (1 / 2 : ℂ)‖ ≤ 0 := by
    simpa [rejected, realize] using hmid
  exact (not_le_of_gt (norm_pos_iff.mpr zeta_midpoint_ne_zero)) hnorm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, -2, ?_⟩
  change ‖riemannZeta (0 : ℂ)‖ ≠ ‖riemannZeta (-2 : ℂ)‖
  have hzero : riemannZeta (-2 : ℂ) = 0 := by
    simpa using riemannZeta_neg_two_mul_nat_add_one 0
  rw [hzero, riemannZeta_zero, norm_zero]
  exact norm_ne_zero_iff.mpr (by norm_num)

def family : Registration arena (type_of% @zeta_reflection_norm_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨zeta_reflection_norm_le, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zeta_reflection_norm_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Analytic.NymanZetaReflectionBound.zeta_reflection_norm_le.audit
  realizationName := `Reg.D5.S3.Weil.Analytic.NymanZetaReflectionBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ z => ‖riemannZeta z‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Analytic.NymanZetaReflectionBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Analytic.NymanZetaReflectionBound
