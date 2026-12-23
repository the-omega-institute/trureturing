import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCandidates
import Reg.Support.DependentFamily

/-! Observe the allowed step permutations. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.CyclicCorrelation

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCandidates

noncomputable section

abbrev signature : Signature where
  Params := Line
  State _ := List Triple
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := List Triple
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => []) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law O := ∀ (l : Line) (choices : List Triple) (d x y : Triple), d ∈ choices →
    compatible baseRow (leftPart l d x ++ rightPart l d y) →
    leftPart l d x ++ rightPart l d y ∈ candidates l (O.readout () l choices)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have bad := law .a124 steps (1,2,3) (4,3,2) (1,1,0)
    (by decide) (by unfold compatible; decide +kernel)
  exact List.not_mem_nil bad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨Line.a124, [], [(1,2,3)], ?_⟩
  change ([] : List Triple) ≠ [(1,2,3)]
  decide

def source_registration : Registration arena (type_of% (@candidates_complete)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@candidates_complete, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (@Subsingleton.elim Unit _ j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@candidates_complete) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCandidates.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCandidates.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCandidates
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCandidates
