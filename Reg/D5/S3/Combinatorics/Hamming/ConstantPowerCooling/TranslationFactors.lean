import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TranslationFactors
import Reg.Support.DependentFamily

/-! Observe the third difference. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane.AffineCover

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TranslationFactors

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
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

def arena : Arena.{0, 0, 0, 0, 0} where
  signature := signature
  Law M := ∀ a b c : Fin 7, tiles a b (M.readout () a c) →
    classes a b c ∧ (∀ i j k, classes i j k → tiles i j k) ∧ obstruction

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law 1 2 0 (by change tiles 1 2 3; unfold tiles; decide +kernel)).1
  exact (by unfold classes; decide : ¬ classes 1 2 0) h

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨0, 0, 1, by change (0 : Fin 7) ≠ 1; decide⟩

def source_registration : Registration arena (type_of% (@tiles_classification)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tiles_classification, rejected, rejected_law⟩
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
    (@tiles_classification) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TranslationFactors.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TranslationFactors.source_registration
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
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TranslationFactors
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","domain","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TranslationFactors
