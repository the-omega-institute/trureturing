import LeanInformationAuditInterface.Contract.Registration
import D5.S1.Words.Sumfree.GreedyThreeSumfreeBoundaryClassification
import Reg.Support.DependentFamily

namespace Reg.D5.S1.Words.Sumfree.GreedyThreeSumfreeBoundaryClassification

open _root_.D5.S1.Words.Sumfree.GreedyThreeSumfreeBoundaryClassification
open _root_.D5.S1.Words.Sumfree.GreedyThreeSumfreeGeneralFamily (S)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

abbrev signature : Signature where
  Params := Nat
  State _ := Nat
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena where
  signature := signature
  Law R := ∀ d : Nat, 3 ≤ d →
    (∀ z, S 1 (d - 1) d z ↔ correctedRange d z) ∧
    ExactPeriods (S 1 (d - 1) d) (preperiod d) (period d) (R.readout () d d)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := fun h => (Nat.lt_irrefl 0) (h 3 (by decide)).2.2.2.1

def source_registration : Registration arena (type_of% (@classification)) where
  actual := realize signature (fun _ _ n => leastModulus n)
    (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@classification, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨3, 3, 4, ?_⟩
    change leastModulus 3 ≠ leastModulus 4
    decide

def audit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@classification) (Realization signature) Unit Unit := {
  unitName := `D5.S1.Words.Sumfree.GreedyThreeSumfreeBoundaryClassification.classification.__information_unit
  realizationName := `Reg.D5.S1.Words.Sumfree.GreedyThreeSumfreeBoundaryClassification.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => leastModulus n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.Sumfree.GreedyThreeSumfreeBoundaryClassification
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S1.Words.Sumfree.GreedyThreeSumfreeBoundaryClassification
