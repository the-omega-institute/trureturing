import D5.S3.Combinatorics.Graph.DoubleStars.OneOmissionStar
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The forcing-order set determines the three-color star threshold. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.DoubleStars.OneOmissionStar

open _root_.D5.S3.Combinatorics.Graph.DoubleStars
open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars (AffinePalette)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph

private abbrev forcingSignature : Signature :=
  signature Unit (fun _ => Nat) (fun _ => Set Nat)

private def actual : Realization forcingSignature :=
  realize forcingSignature (fun _ _ m => {n | AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin (2 * m + 1))) n}) (fun e => nomatch e)

private def rejected : Realization forcingSignature :=
  realize forcingSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private def thresholdArena : Arena where
  signature := forcingSignature
  Law R := ∀ m, IsLeast (R.readout () () m) (3 * m + 2)

private theorem rejected_fails : ¬ thresholdArena.Law rejected := by
  intro h
  exact (h 0).1

private theorem dependence : ObservationalDependence forcingSignature actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin 1)) 2 =
      AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin 3)) 2 := congrFun h 2
  have positive : AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin 1)) 2 := (star_threshold 0).1
  have hmem : (2 : Nat) ∈ {n | AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin (2 * 1 + 1))) n} := Eq.mp he positive
  have hmin := (star_threshold 1).2 hmem
  omega

def thresholdFamily : Registration thresholdArena (type_of% star_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨star_threshold, rejected, rejected_fails⟩
  sensitivity := sensitivity thresholdArena.Law actual rejected rejected_fails
  dependence := dependence

def thresholdRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    star_threshold (Realization forcingSignature) Unit Unit where
  unitName := Lean.Name.str ``star_threshold "__information_unit"
  realizationName := ``thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨thresholdArena⟩
  objectArena := .source ⟨thresholdArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source thresholdArena ⟨thresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize forcingSignature
    (fun _ _ m => {n | AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin (2 * m + 1))) n}) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DoubleStars.OneOmissionStar
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.DoubleStars.OneOmissionStar
