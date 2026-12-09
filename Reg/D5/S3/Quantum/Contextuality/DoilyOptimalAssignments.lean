import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Contextuality.DoilyOptimalAssignments
import Reg.Support.DependentFamily

/-! Source-bound audit of the discrepancy map for one labeled Pauli doily. -/

namespace Reg.D5.S3.Quantum.Contextuality.DoilyOptimalAssignments

open _root_.D5.S3.Quantum.Contextuality.DoilyOptimalAssignments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

noncomputable section

/-- Read the mismatch map as a function of the labeled valuation. -/
abbrev signature : Signature where
  Params := Unit
  State _ := Bits 15
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bits 15 → Bits 15
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ s => mismatch s) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ s, Classification s (R.readout () () s)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hodd : GridOdd pauliSign := (result pauliSign).pauli.2.2.2.2.2
  have hb := ((h pauliSign).assignments hodd).minimum_bound 0
  change 3 ≤ (support 0).card at hb
  exact (by decide : ¬ 3 ≤ (support 0).card) hb

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, fun _ => 1, ?_⟩
  intro h
  have he := congrFun (congrFun h (0 : Bits 15)) (0 : Fin 15)
  change mismatch 0 0 0 = mismatch (fun _ => 1) 0 0 at he
  exact (by decide : mismatch 0 0 0 ≠ mismatch (fun _ => 1) 0 0) he

def source_registration : Registration arena (∀ s, Classification s (mismatch s)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Quantum.Contextuality.DoilyOptimalAssignments.result.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Contextuality.DoilyOptimalAssignments.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => mismatch s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Contextuality.DoilyOptimalAssignments
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end

end Reg.D5.S3.Quantum.Contextuality.DoilyOptimalAssignments
