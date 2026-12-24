import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorWitness
import Reg.Support.DependentFamily

/-! Observe the second group label. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.CyclicExterior

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorWitness

noncomputable section

abbrev signature : Signature.{0, 0, 0, 0, 0} where
  Params := Fin 7
  State _ := Fin 7
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Fin 7
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena.{0, 0, 0, 0, 0} where
  signature := signature
  Law M := ∀ x y : Fin 7, x ≠ M.readout () x y → localLaws ∧ crossCount x y = 7

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have eq := (law 1 1 (by change (1 : Fin 7) ≠ 0; decide)).2
  exact (by decide +kernel : crossCount 1 1 ≠ 7) eq

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨0, 0, 1, by change (0 : Fin 7) ≠ 1; decide⟩

def source_registration : Registration arena (type_of% (@exterior_witness)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exterior_witness, rejected, rejected_law⟩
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
    (@exterior_witness) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorWitness.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorWitness.source_registration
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
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorWitness
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","domain","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ExteriorWitness
