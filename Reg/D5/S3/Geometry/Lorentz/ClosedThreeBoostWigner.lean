import D5.S3.Geometry.Lorentz.ClosedThreeBoostWigner
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.ClosedThreeBoostWigner

open _root_.D5.S3.Geometry.Lorentz.ClosedThreeBoostWigner
open _root_.D5.S3.Geometry.Lorentz.TwoBoostWigner
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Real

noncomputable section

private abbrev budgetSignature := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def budgetReadout : Realization budgetSignature :=
  realize budgetSignature (fun _ _ P => cosh (P / 6)) (fun e => nomatch e)

private def zeroReadout : Realization budgetSignature :=
  realize budgetSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev totalArena : Arena where
  signature := budgetSignature
  Law O := ∀ P Ω : ℝ,
    let R := O.readout () () P
    (∃ a b c θ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = P ∧
      radius a b θ = cosh (c / 2) ∧ 2 * halfAngle a b θ = Ω) ↔
      0 ≤ P ∧ |Ω| ≤ 2 * arccos ((3 * R ^ 2 - 1) / (2 * R ^ 3))

private theorem zero_rejected : ¬ totalArena.Law zeroReadout := by
  intro h
  have hbound : (0 : ℝ) ≤ 0 ∧ |π| ≤ 2 * arccos ((3 * 0 ^ 2 - 1) / (2 * 0 ^ 3)) := by
    simp [abs_of_pos pi_pos, arccos_zero]
    linarith
  have hbad := ((total_interval 0 π).mp ((h 0 π).mpr hbound)).2
  norm_num [abs_of_pos pi_pos] at hbad
  exact pi_pos.not_ge hbad

def totalSource : Registration totalArena (type_of% @total_interval) where
  actual := budgetReadout
  bridge := Iff.rfl
  variation := ⟨@total_interval, zeroReadout, zero_rejected⟩
  sensitivity := sensitivity totalArena.Law budgetReadout zeroReadout zero_rejected
  dependence := by
    intro role
    refine ⟨(), 0, 6, ?_⟩
    change cosh (0 / 6) ≠ cosh (6 / 6)
    norm_num [ne_of_lt (one_lt_cosh.mpr one_ne_zero)]

def totalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@total_interval) (Realization budgetSignature) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.ClosedThreeBoostWigner.total_interval.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.ClosedThreeBoostWigner.totalSource
  realizationSource := none
  generated := false
  arena := .source ⟨totalArena⟩
  objectArena := .source ⟨totalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source totalArena ⟨totalSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize budgetSignature (fun _ _ P => cosh (P / 6)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.ClosedThreeBoostWigner
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.ClosedThreeBoostWigner
