import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCorrelation
import Reg.Support.DependentFamily

/-! Observe the cyclic dot product. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.CyclicCorrelation

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCorrelation

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := Columns
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => dot y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 35791394) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law O := ∀ cs : Columns, (∀ t, hits (diffs cs) t = 2) ↔
    O.readout () () cs % 268435455 = 35791394 ∧ ∀ t, hits (diffs cs) t ≤ 14

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have bad := (law []).mpr ⟨by change 35791394 % 268435455 = (35791394 : Nat); decide,
    by intro t; simp [hits, diffs]⟩ 0
  simp [hits, diffs] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), [], [([0],[0])], ?_⟩
  change dot [] ≠ dot [([0],[0])]
  decide

def source_registration : Registration arena (type_of% (@correlation_test)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@correlation_test, rejected, rejected_law⟩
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
    (@correlation_test) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCorrelation.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCorrelation.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => dot F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCorrelation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","arg","fn","arg","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CyclicCorrelation
