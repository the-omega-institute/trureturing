import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask

open _root_.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit Complex
open scoped ComplexConjugate

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature := SingleDependentReadout.signature (Fin 5 × Fin 5)
  (fun _ => ℂ) (fun _ => ℂ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ a z => pairedMoment a.1 a.2 z) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (a b : Fin 5) (z : ℂ), ‖z‖=1 → r.readout () (a,b) z =
    if a = b then 1 else if a = 4 ∧ b = 0 then z^4 else if a = 0 ∧ b = 4 then conj (z^4) else 0

private theorem rejects_erasure : ¬ arena.Law erased := by
  intro h
  have e := h 0 0 1 (by simp)
  change (0 : ℂ) = if (0 : Fin 5) = 0 then 1 else _ at e
  simp at e

private noncomputable def rotated : ℂ := exp (((Real.pi / 4 : ℝ) : ℂ) * I)

private theorem rotated_unit : ‖rotated‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem rotated_fourth : rotated^4 = -1 := by
  unfold rotated
  rw [← exp_nat_mul]
  have arg : (4 : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * I) = (↑Real.pi : ℂ) * I := by
    push_cast
    ring
  simpa only [Nat.cast_ofNat, arg] using Complex.exp_pi_mul_I

private theorem exact_distinguishes : pairedMoment 4 0 1 ≠ pairedMoment 4 0 rotated := by
  rw [pairedMoment_eq 4 0 1 (by simp), pairedMoment_eq 4 0 rotated rotated_unit]
  norm_num [rotated_fourth]

noncomputable def source : Registration arena (type_of% (@pairedMoment_eq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pairedMoment_eq, erased, rejects_erasure⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased rejects_erasure
  dependence := by
    rintro ⟨⟩
    exact ⟨(4,0), 1, rotated, exact_distinguishes⟩

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairedMoment_eq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask.pairedMoment_eq.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ a z => pairedMoment a.1 a.2 z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.QuarticPhaseMask
