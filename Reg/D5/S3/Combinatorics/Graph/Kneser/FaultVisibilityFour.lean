import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFour
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Selected-pair cardinality in the two visibility maxima at order `k + 4`. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFour

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun k => Finset (Edge (k + 4))) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ X => X.card) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev mutualArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), 60 ≤ k →
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 4)), R.readout () k X = q ∧ MutualShortest X k}
      ((k + 4).choose 2 - k - 7)

abbrev outerArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), 60 ≤ k →
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 4)), R.readout () k X = q ∧ OuterShortest X k}
      ((k + 4).choose 2 - k - 10)

private theorem rejected_law (visibility : (k : ℕ) → Finset (Edge (k + 4)) → Prop)
    (offset : ℕ) (hpositive : 0 < (60 + 4 : ℕ).choose 2 - 60 - offset) :
    ¬ (∀ (k : ℕ), 60 ≤ k →
      IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 4)), rejected.readout () k X = q ∧ visibility k X}
        ((k + 4).choose 2 - k - offset)) := by
  intro h
  obtain ⟨_, hcard, _⟩ := (h 60 (by decide)).1
  exact (Nat.ne_of_gt hpositive) hcard.symm

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  cases role
  let e : Edge (60 + 4) := ⟨{0, 1}, by decide⟩
  refine ⟨60, ∅, {e}, ?_⟩
  simp [actual, realize]

def mutualSource : Registration mutualArena (type_of% (@mutual_four_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mutual_four_exact, rejected,
    rejected_law (fun k X => MutualShortest X k) 7 (by decide)⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity mutualArena.Law actual rejected
    (rejected_law (fun k X => MutualShortest X k) 7 (by decide))
  dependence := actual_depends

def mutualRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mutual_four_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``mutual_four_exact "__information_unit"
  realizationName := ``mutualSource
  realizationSource := none
  generated := false
  arena := .source ⟨mutualArena⟩
  objectArena := .source ⟨mutualArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source mutualArena ⟨mutualSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFour
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def outerSource : Registration outerArena (type_of% (@outer_four_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@outer_four_exact, rejected,
    rejected_law (fun k X => OuterShortest X k) 10 (by decide)⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity outerArena.Law actual rejected
    (rejected_law (fun k X => OuterShortest X k) 10 (by decide))
  dependence := actual_depends

def outerRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outer_four_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``outer_four_exact "__information_unit"
  realizationName := ``outerSource
  realizationSource := none
  generated := false
  arena := .source ⟨outerArena⟩
  objectArena := .source ⟨outerArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source outerArena ⟨outerSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFour
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe u

noncomputable section

open Finset SimpleGraph
open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.DegreeTriple

abbrev residualCardSignature : Signature where
  Params := Type u
  State V := Finset (Sym2 V)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def residualCardActual : Realization residualCardSignature.{u} :=
  realize residualCardSignature (fun _ _ R => R.card) (fun e => nomatch e)

private def threeEdgesCoverRejected : Realization residualCardSignature.{u} :=
  realize residualCardSignature (fun _ _ _ => 3) (fun e => nomatch e)

abbrev threeEdgesCoverArena : Arena where
  signature := residualCardSignature.{u}
  Law F := ∀ {V : Type u} [DecidableEq V] (R : Finset (Sym2 V)) (S : Finset V),
    F.readout () V R = 3 → 5 < S.card →
    (∀ e ∈ R, ¬e.IsDiag ∧ e.toFinset ⊆ S) →
    ∃ T : Finset V, T ⊆ S ∧ T.card = 3 ∧
      (∀ f ∈ R, ¬Disjoint f.toFinset T) ∧
      (R.filter (fun f => f.toFinset ⊆ T)).card ≤ 1

private abbrev LiftedFin (n : ℕ) := ULift.{u} (Fin n)

private def matchingFour : Finset (Sym2 (LiftedFin.{u} 8)) :=
  {s(⟨0⟩, ⟨1⟩), s(⟨2⟩, ⟨3⟩), s(⟨4⟩, ⟨5⟩), s(⟨6⟩, ⟨7⟩)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- Kernel reduction checks all subsets of the eight vertices.
private theorem matchingFour_no_triple :
    ∀ T : Finset (LiftedFin.{u} 8), T.card = 3 →
      ¬ (∀ f ∈ matchingFour, ¬Disjoint f.toFinset T) := by
  decide

private theorem threeEdgesCoverRejectedLaw :
    ¬ threeEdgesCoverArena.{u}.Law threeEdgesCoverRejected := by
  intro h
  have hEdges : ∀ e ∈ matchingFour.{u}, ¬e.IsDiag ∧
      e.toFinset ⊆ (univ : Finset (LiftedFin.{u} 8)) := by decide
  obtain ⟨T, _, hT, hCover, _⟩ := h matchingFour univ rfl (by decide) hEdges
  exact matchingFour_no_triple T hT hCover

private theorem residualCardDependence :
    ObservationalDependence residualCardSignature.{u} residualCardActual := by
  intro i
  let V := ULift.{u} Unit
  let v : V := ⟨()⟩
  exact ⟨V, ∅, {s(v, v)}, by simp [residualCardActual, realize]⟩

def threeEdgesCoverSource :
    Registration threeEdgesCoverArena.{u} (type_of% @three_edges_cover.{u}) where
  actual := residualCardActual
  bridge := Iff.rfl
  variation := ⟨@three_edges_cover.{u}, threeEdgesCoverRejected, threeEdgesCoverRejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨threeEdgesCoverRejected, ?_, rfl, threeEdgesCoverRejectedLaw⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := residualCardDependence

private def universalThreeResidualRejected : Realization residualCardSignature.{u} :=
  realize residualCardSignature (fun _ _ _ => 9) (fun e => nomatch e)

abbrev universalThreeResidualArena : Arena where
  signature := residualCardSignature.{u}
  Law F := ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V), G.IsUniversal a →
      6 < Fintype.card V → F.readout () V G.edgeFinset = Fintype.card V + 2 →
      ∃ T : Finset V, T.card = 3 ∧ (internal G T).card ≤ 1 ∧ 6 ≤ (touching G T).card

private def sevenStar : SimpleGraph (LiftedFin.{u} 7) := starGraph ⟨0⟩

private abbrev sevenStarDecision : DecidableRel sevenStar.{u}.Adj :=
  inferInstanceAs (DecidableRel (starGraph (⟨0⟩ : LiftedFin.{u} 7)).Adj)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- Kernel reduction counts edges for each triple in the seven-vertex star.
private theorem sevenStar_triple_counts :
    ∀ T : Finset (LiftedFin.{u} 7), T.card = 3 →
      if (⟨0⟩ : LiftedFin.{u} 7) ∈ T then (@internal _ _ _ sevenStar sevenStarDecision T).card = 2
      else (@touching _ _ _ sevenStar sevenStarDecision T).card = 3 := by
  decide

private theorem universalThreeResidualRejectedLaw :
    ¬ universalThreeResidualArena.{u}.Law universalThreeResidualRejected := by
  intro h
  obtain ⟨T, hT, hInternal, hTouching⟩ :=
    @h (LiftedFin.{u} 7) inferInstance inferInstance sevenStar sevenStarDecision
      ⟨0⟩ isUniversal_starGraph_self (by decide) (by decide)
  have hCounts := sevenStar_triple_counts T hT
  by_cases hCenter : (⟨0⟩ : LiftedFin.{u} 7) ∈ T
  · have hc : (@internal _ _ _ sevenStar sevenStarDecision T).card = 2 := by
      simpa only [ite_eq_left hCenter] using hCounts
    exact (by decide : ¬ 2 ≤ 1) (hc ▸ hInternal)
  · have hc : (@touching _ _ _ sevenStar sevenStarDecision T).card = 3 := by
      simpa only [ite_eq_right hCenter] using hCounts
    exact (by decide : ¬ 6 ≤ 3) (hc ▸ hTouching)

def universalThreeResidualSource :
    Registration universalThreeResidualArena.{u}
      (type_of% @universal_three_residual_obstruction.{u}) where
  actual := residualCardActual
  bridge := Iff.rfl
  variation := ⟨@universal_three_residual_obstruction.{u}, universalThreeResidualRejected,
    universalThreeResidualRejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨universalThreeResidualRejected, ?_, rfl, universalThreeResidualRejectedLaw⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := residualCardDependence

def threeEdgesCoverRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_edges_cover.{u}) (Realization residualCardSignature.{u}) Unit Unit where
  unitName := Lean.Name.str ``three_edges_cover "__information_unit"
  realizationName := ``threeEdgesCoverSource
  realizationSource := none
  generated := false
  arena := .source ⟨threeEdgesCoverArena.{u}⟩
  objectArena := .source ⟨threeEdgesCoverArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source threeEdgesCoverArena.{u} ⟨threeEdgesCoverSource.{u}⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize residualCardSignature.{u} (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFour
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def universalThreeResidualRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@universal_three_residual_obstruction.{u})
    (Realization residualCardSignature.{u}) Unit Unit where
  unitName := Lean.Name.str ``universal_three_residual_obstruction "__information_unit"
  realizationName := ``universalThreeResidualSource
  realizationSource := none
  generated := false
  arena := .source ⟨universalThreeResidualArena.{u}⟩
  objectArena := .source ⟨universalThreeResidualArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source universalThreeResidualArena.{u} ⟨universalThreeResidualSource.{u}⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize residualCardSignature.{u} (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFour
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFour
