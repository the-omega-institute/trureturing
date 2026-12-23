import D5.S3.Combinatorics.Graph.Products.OddCylinderMajority
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The majority C-chromatic number as a function of path half-height at fixed cycle width. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Products.OddCylinderMajority

open _root_.D5.S3.Combinatorics.Graph.Products.OddCylinderMajority
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ m t => oddCylinderNumber m t) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ m t : ℕ, 4 ≤ m → 1 ≤ t → R.readout () m t = 1 + t * (m / 2)

private theorem constant_zero_invalid : ¬ arena.Law constantZero := by
  intro h
  have hvalue := h 4 1 (by decide) (by decide)
  exact (by decide : (0 : ℕ) ≠ 3) hvalue

noncomputable def evidence : Registration arena (type_of% (@oddCylinderNumber_eq)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@oddCylinderNumber_eq, constantZero, constant_zero_invalid⟩
  sensitivity := sensitivity arena.Law actual constantZero constant_zero_invalid
  dependence := by
    intro role
    cases role
    refine ⟨19, 5, 1, ?_⟩
    have h46 : majorityNumber ((SimpleGraph.cycleGraph 19).boxProd (SimpleGraph.pathGraph 11)) =
        46 :=
      oddCylinderNumber_eq 19 5 (by decide) (by decide)
    have h10 : oddCylinderNumber 19 1 = 10 :=
      oddCylinderNumber_eq 19 1 (by decide) (by decide)
    change majorityNumber ((SimpleGraph.cycleGraph 19).boxProd (SimpleGraph.pathGraph 11)) ≠
      oddCylinderNumber 19 1
    rw [h46, h10]
    decide

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@oddCylinderNumber_eq) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Products.OddCylinderMajority.oddCylinderNumber_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Products.OddCylinderMajority.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ m t => oddCylinderNumber m t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Products.OddCylinderMajority
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Products.OddCylinderMajority
