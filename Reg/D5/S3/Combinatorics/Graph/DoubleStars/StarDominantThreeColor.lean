import D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The one-omission star forcing set is the threshold in the double-star comparison. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor

open _root_.D5.S3.Combinatorics.Graph.DoubleStars
open _root_.D5.S3.Combinatorics.Graph.BalancedDoubleStars (AffinePalette)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph

private abbrev comparisonSignature : Signature :=
  signature Unit (fun _ => Nat) (fun _ => Set Nat)

private def actual : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ a => {n | AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin (2 * a + 2 + 1))) n})
    (fun e => nomatch e)

private def rejected : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private def familyArena : Arena where
  signature := comparisonSignature
  Law R := ∀ a : Nat, 4 ≤ a →
    IsLeast (R.readout () () a) (3 * a + 5) ∧
    a + (2 * a + 2) + 2 < 3 * a + 5 ∧
    ∃ χ : TopEdgeLabeling (Fin (3 * a + 5)) (Fin 3),
      ¬ AffinePalette.HasCopy (AffinePalette.doubleStar a (2 * a + 2)) χ

private theorem rejected_fails : ¬ familyArena.Law rejected := by
  intro h
  exact (h 4 le_rfl).1.1

private theorem dependence : ObservationalDependence comparisonSignature actual := by
  intro _
  refine ⟨(), 4, 5, fun h => ?_⟩
  have he : AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin 11)) 17 =
      AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin 13)) 17 := congrFun h 17
  have positive : AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin 11)) 17 := (star_dominant_counterexamples 4 le_rfl).1.1
  have hmem : (17 : Nat) ∈ {n | AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin (2 * 5 + 2 + 1))) n} := Eq.mp he positive
  have hmin := (star_dominant_counterexamples 5 (by decide)).1.2 hmem
  omega

def comparisonFamily : Registration familyArena (type_of% star_dominant_counterexamples) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨star_dominant_counterexamples, rejected, rejected_fails⟩
  sensitivity := sensitivity familyArena.Law actual rejected rejected_fails
  dependence := dependence

def comparisonRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    star_dominant_counterexamples (Realization comparisonSignature) Unit Unit where
  unitName := Lean.Name.str ``star_dominant_counterexamples "__information_unit"
  realizationName := ``comparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨familyArena⟩
  objectArena := .source ⟨familyArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source familyArena ⟨comparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature
    (fun _ _ a => {n | AffinePalette.Forces 3 (starGraph (.inl () : Unit ⊕ Fin (2 * a + 2 + 1))) n}) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor
