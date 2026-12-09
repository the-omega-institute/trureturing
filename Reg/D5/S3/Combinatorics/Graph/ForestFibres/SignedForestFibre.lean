import D5.S3.Combinatorics.Graph.ForestFibres.SignedForestFibre
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The observed scalar is the original signed sum over actual covered maps. -/

namespace Reg.D5.S3.Combinatorics.Graph.ForestFibres.SignedForestFibre

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.ForestFibres.SignedForestFibre
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

noncomputable section

private structure Inputs where
  Carrier : Type u
  finite : Fintype Carrier
  graph : SimpleGraph Carrier

private abbrev signature : Signature where
  Params := Inputs.{u}
  State p := Set p.Carrier
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p W => @signedMass p.Carrier p.finite p.graph W)
    (fun e => nomatch e)

private def zeroFamily : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

open scoped Classical in
private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {H : SimpleGraph V} {W : Set V} [fV : Fintype V],
    H.IsAcyclic → R.readout () ⟨V, fV, H⟩ W = if Separated H W then 1 else 0

private abbrev Pair := ULift.{u} Bool

private def pairGraph : SimpleGraph Pair.{u} := ⊤

private theorem pairAcyclic : pairGraph.{u}.IsAcyclic :=
  SimpleGraph.IsAcyclic.of_card_le_two (by simp [Pair])

private theorem separated_empty : Separated pairGraph.{u} (∅ : Set Pair) := by
  simp [Separated]

private theorem not_separated_all : ¬Separated pairGraph.{u} (Set.univ : Set Pair) := by
  intro h
  have he := h ⟨false⟩ (Set.mem_univ _) ⟨true⟩ (Set.mem_univ _)
    (show pairGraph.Reachable ⟨false⟩ ⟨true⟩ from
      (show pairGraph.Adj ⟨false⟩ ⟨true⟩ from by decide).reachable)
  have := congrArg ULift.down he
  cases this

private theorem rejectsZero : ¬arena.{u}.Law zeroFamily := by
  intro h
  have he := h (H := pairGraph.{u}) (W := ∅) pairAcyclic
  change (0 : ℤ) = if Separated pairGraph (∅ : Set Pair) then 1 else 0 at he
  rw [if_pos separated_empty] at he
  exact Int.zero_ne_one he

private theorem dependsOnMarks : ObservationalDependence signature.{u} actual := by
  intro role
  refine ⟨⟨Pair, inferInstance, pairGraph⟩, ∅, Set.univ, ?_⟩
  change signedMass pairGraph (∅ : Set Pair) ≠ signedMass pairGraph (Set.univ : Set Pair)
  rw [signedMass_forest pairAcyclic, signedMass_forest pairAcyclic,
    if_pos separated_empty, if_neg not_separated_all]
  decide

def massEvidence : Registration arena.{u} (type_of% (@signedMass_forest.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signedMass_forest.{u}, zeroFamily, rejectsZero⟩
  sensitivity := ⟨fun _ => ⟨zeroFamily, fun _ hj => (hj (Subsingleton.elim _ _)).elim,
    funext (fun e => nomatch e), rejectsZero⟩, fun e => nomatch e⟩
  dependence := dependsOnMarks

def massRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@signedMass_forest.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ForestFibres.SignedForestFibre.signedMass_forest.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ForestFibres.SignedForestFibre.massEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨massEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ForestFibres.SignedForestFibre
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.ForestFibres.SignedForestFibre
