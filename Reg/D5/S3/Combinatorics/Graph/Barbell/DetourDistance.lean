import D5.S3.Combinatorics.Graph.Barbell.DetourDistance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Barbell.DetourDistance

open AlsinaiAhmed.Barbell
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ d L => arithmeticNumber d L) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d L : ℕ), 2 ≤ d → 1 ≤ L →
    IsLeast (maximalOrders d L) (R.readout () d L)

private theorem constant_zero_invalid : ¬ arena.Law constantZero := by
  intro h
  have hmin := lower_detour_different_distance 2 1 (by decide) (by decide)
  have hbound := hmin.2 (h 2 1 (by decide) (by decide)).1
  change 2 ≤ 0 at hbound
  omega

def evidence : Registration arena (type_of% (@lower_detour_different_distance)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lower_detour_different_distance, constantZero, constant_zero_invalid⟩
  sensitivity := sensitivity arena.Law actual constantZero constant_zero_invalid
  dependence := by
    intro role
    cases role
    exact ⟨2, 1, 2, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@lower_detour_different_distance) (Realization signature) Unit Unit where
  unitName := `AlsinaiAhmed.Barbell.lower_detour_different_distance.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Barbell.DetourDistance.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d L => arithmeticNumber d L) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Barbell.DetourDistance
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Barbell.DetourDistance
