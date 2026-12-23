import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicExclusion
import Reg.Support.DependentFamily

/-! Observe the third normalized row. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.CyclicCorrelation

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicExclusion

noncomputable section

abbrev signature : Signature where
  Params := Row
  State _ := Row
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Row
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ a _ => a) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law O := ∀ a b c : Row,
    normalized .a124 a → normalized .b235 b → normalized .c156 c →
    compatible baseRow a → compatible baseRow b → compatible baseRow c →
    compatible a b → compatible a c → ¬ compatible b (O.readout () a c)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  apply law [[0],[4,5],[3,5],[2],[1,4],[1],[0]]
    [[0],[3],[0,3],[4,5],[5],[2,4],[6]]
    [[0],[2,3],[5],[4],[5],[2,4],[3,6]]
  · exact ⟨(1,2,3),by decide,(4,3,2),(1,1,0),rfl⟩
  · exact ⟨(3,1,2),by decide,(3,0,4),(5,2,6),rfl⟩
  · exact ⟨(1,2,3),by decide,(2,5,4),(5,2,3),rfl⟩
  all_goals unfold compatible; decide +kernel

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨[], [], [[0]], ?_⟩
  change ([] : Row) ≠ [[0]]
  decide

def source_registration : Registration arena (type_of% (@four_row_obstruction)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@four_row_obstruction, rejected, rejected_law⟩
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
    (@four_row_obstruction) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicExclusion.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicExclusion.source_registration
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
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicExclusion
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","arg","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicExclusion
