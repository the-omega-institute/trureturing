import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.UniDomination.FoucaudRationalThreshold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Reg.D5.S3.Combinatorics.Graph.UniDomination.FoucaudRationalThreshold

open _root_.Complexity
open _root_.GraphDomination45946 (AdjacencyMatrix thresholdLanguage thresholdLanguage_encode_iff)
open _root_.D5.S3.Combinatorics.Graph.UniDomination.FoucaudRationalThreshold (registered_45946)
open _root_.D5.S3.ConceptDynamics.InformationEscape
open LeanInformationAudit

private theorem emptyGraphWord_mem : thresholdLanguage 2 1 [false] := by
  let A : AdjacencyMatrix 0 := AdjacencyMatrix.ofGraph ⊥
  have hword : A.encode = [false] := rfl
  rw [← hword, thresholdLanguage_encode_iff 2 1 (by decide) A]
  simp [GraphDomination45946.targetThreshold]

private theorem thresholdTwo_complete : NPComplete (thresholdLanguage 2 1) :=
  registered_45946 2 1 (by decide) (by norm_num) (by norm_num)

private theorem emptyLanguage_not_complete : ¬ NPComplete (fun _ : Word => False) := by
  intro h
  obtain ⟨f, _, correct⟩ := h.2 _ thresholdTwo_complete.1
  exact (correct [false]).mp emptyGraphWord_mem

abbrev signature : DependentFamily.Signature where
  Params := Unit
  State := fun _ => Language
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Bool
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ language => @decide (NPComplete language) (Classical.propDecidable _)) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (a d : ℕ) (_ : 0 < d) (_ : 1 < (a : ℚ) / d) (_ : (a : ℚ) / d < 4),
    R.readout () () (thresholdLanguage a d) = true

abbrev statement := type_of% (@registered_45946)

private theorem source_bridge : statement ↔ arena.Law actual := by
  simp [statement, arena, actual, DependentFamily.realize]

def erased : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => false) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact Bool.noConfusion (h 2 1 (by decide) (by norm_num) (by norm_num))

noncomputable def family : DependentFamily.Registration arena statement where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp registered_45946, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    refine ⟨(), thresholdLanguage 2 1, (fun _ => False), ?_⟩
    have yes := @decide_eq_true _ (Classical.propDecidable _) thresholdTwo_complete
    have no := @decide_eq_false _ (Classical.propDecidable _) emptyLanguage_not_complete
    simp [actual, DependentFamily.realize, yes, no]

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@registered_45946) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.UniDomination.FoucaudRationalThreshold.registered_45946.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.UniDomination.FoucaudRationalThreshold.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ _ language => @decide (NPComplete language) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.UniDomination.FoucaudRationalThreshold
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.UniDomination.FoucaudRationalThreshold
