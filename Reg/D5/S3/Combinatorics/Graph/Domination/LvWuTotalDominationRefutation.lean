import D5.S3.Combinatorics.Graph.Domination.LvWuTotalDominationRefutation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits of the pair count, order bound and explicit graph. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Domination.LvWuTotalDominationRefutation
open _root_.D5.S3.Combinatorics.Graph.Domination.LvWuTotalDominationRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Finset
open scoped BigOperators
noncomputable section

private abbrev PairParams.{u} :=
  Σ V : Type u, Σ G : SimpleGraph V, Σ _ : DecidableRel G.Adj, Finset V

private abbrev pairSignature.{u} : Signature :=
  signature PairParams.{u} (fun p => p.1) (fun p => Finset p.1)

private def pairActual.{u} : Realization pairSignature.{u} :=
  realize pairSignature
    (fun _ p x => letI : DecidableRel p.2.1.Adj := p.2.2.1
                  selectedNeighbors p.2.1 p.2.2.2 x)
    (fun e => nomatch e)

private def pairBad.{u} : Realization pairSignature.{u} :=
  realize pairSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev pairArena.{u} : Arena where
  signature := pairSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [a : DecidableRel G.Adj] (S : Finset V),
      (∑ p ∈ S, ∑ q ∈ S.erase p, Fintype.card (G.commonNeighbors p q)) =
        ∑ x : V, (R.readout () ⟨V, G, a, S⟩ x).card *
          ((selectedNeighbors G S x).card - 1)

private theorem pairRejected.{u} : ¬ pairArena.{u}.Law pairBad := by
  intro h
  let V := ULift.{u} (Fin 3)
  let G : SimpleGraph V := ⊤
  have ht := h G univ
  have hf : ¬ ((∑ p ∈ (univ : Finset V), ∑ q ∈ (univ : Finset V).erase p,
      Fintype.card (G.commonNeighbors p q)) = 0) := by decide
  apply hf
  simpa [pairBad, realize] using ht

private theorem pairDependence.{u} : ObservationalDependence pairSignature.{u} pairActual := by
  intro i
  cases i
  let V := ULift.{u} (Fin 3)
  let G : SimpleGraph V := ⊤
  refine ⟨⟨V, G, inferInstance, {⟨0⟩}⟩, ⟨0⟩, ⟨1⟩, ?_⟩
  decide

def pairFamily.{u} : Registration pairArena.{u} (type_of% @sum_commonNeighbor_card.{u}) where
  actual := pairActual
  bridge := Iff.rfl
  variation := ⟨@sum_commonNeighbor_card, pairBad, pairRejected⟩
  sensitivity := sensitivity pairArena.Law pairActual pairBad pairRejected
  dependence := pairDependence

def pairAudit.{u} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_commonNeighbor_card.{u}) (Realization pairSignature.{u}) Unit Unit where
  unitName := .str ``sum_commonNeighbor_card "__information_unit"
  realizationName := ``pairFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena ⟨pairFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSignature
    (fun _ p x => letI : DecidableRel p.2.1.Adj := p.2.2.1
                  selectedNeighbors p.2.1 p.2.2.2 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.LvWuTotalDominationRefutation
    definition := none
    coordinates := #[0, 3, 5]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "body", "fn", "arg", "arg"]
        stateBinder := 6
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev boundSignature : Signature :=
  signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def boundActual : Realization boundSignature :=
  realize boundSignature (fun _ _ d => (2 * d + 1)^2) (fun e => nomatch e)

private def boundBad : Realization boundSignature :=
  realize boundSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev boundArena.{u} : Arena where
  signature := boundSignature
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {d : ℕ}
    (_ : G.IsRegularOfDegree d) (_ : IsTotalOneTwoSet G S)
    (_ : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ∃ x, G.Adj p x ∧ G.Adj q x),
    8 * Fintype.card V ≤ R.readout () () d

private theorem boundRejected.{u} : ¬ boundArena.{u}.Law boundBad := by
  intro h
  let V := ULift.{u} (Fin 3)
  let G : SimpleGraph V := ⊤
  have hreg : G.IsRegularOfDegree 2 := by
    change ∀ v : V, G.degree v = 2
    decide
  have hS : IsTotalOneTwoSet G univ := by
    unfold IsTotalOneTwoSet selectedNeighbors
    decide
  have hc : ∀ p ∈ (univ : Finset V), ∀ q ∈ (univ : Finset V), p ≠ q →
      ∃ x, G.Adj p x ∧ G.Adj q x := by decide
  have he := h G univ hreg hS hc
  have : 8 * Fintype.card V ≤ 0 := he
  exact (by decide : ¬ (8 * Fintype.card V ≤ 0)) this

def boundFamily.{u} : Registration boundArena.{u} (type_of% @order_bound_of_commonNeighbors.{u}) where
  actual := boundActual
  bridge := Iff.rfl
  variation := ⟨@order_bound_of_commonNeighbors, boundBad, boundRejected⟩
  sensitivity := sensitivity boundArena.Law boundActual boundBad boundRejected
  dependence := by
    intro i
    cases i
    exact ⟨(), 0, 1, by decide⟩

def boundAudit.{u} : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@order_bound_of_commonNeighbors.{u}) (Realization boundSignature) Unit Unit where
  unitName := .str ``order_bound_of_commonNeighbors "__information_unit"
  realizationName := ``boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize boundSignature (fun _ _ d => (2 * d + 1)^2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.LvWuTotalDominationRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev regularSignature : Signature :=
  signature Unit (fun _ => Fin 11) (fun _ => Finset (Fin 11))

private def regularActual : Realization regularSignature :=
  realize regularSignature (fun _ _ p => counterexample.neighborFinset p) (fun e => nomatch e)

private def regularBad : Realization regularSignature :=
  realize regularSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev regularArena : Arena where
  signature := regularSignature
  Law R := ∀ p : Fin 11, (R.readout () () p).card = 4

private theorem regularRejected : ¬ regularArena.Law regularBad := by
  intro h
  exact (by decide : ¬ ((0 : ℕ) = 4)) (h 0)

def regularFamily : Registration regularArena (type_of% @counterexample_regular) where
  actual := regularActual
  bridge := Iff.rfl
  variation := ⟨counterexample_regular, regularBad, regularRejected⟩
  sensitivity := sensitivity regularArena.Law regularActual regularBad regularRejected
  dependence := by
    intro i
    cases i
    exact ⟨(), 0, 1, by decide⟩

def regularAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@counterexample_regular) (Realization regularSignature) Unit Unit where
  unitName := .str ``counterexample_regular "__information_unit"
  realizationName := ``regularFamily
  realizationSource := none
  generated := false
  arena := .source ⟨regularArena⟩
  objectArena := .source ⟨regularArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source regularArena ⟨regularFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize regularSignature (fun _ _ p => counterexample.neighborFinset p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.LvWuTotalDominationRefutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev commonSignature : Signature :=
  signature (Fin 11) (fun _ => Fin 11) (fun _ => Bool)

private def commonActual : Realization commonSignature :=
  realize commonSignature (fun _ p x => decide (counterexample.Adj p x)) (fun e => nomatch e)

private def commonBad : Realization commonSignature :=
  realize commonSignature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev commonArena : Arena where
  signature := commonSignature
  Law R := ∀ p q : Fin 11, p ≠ q → ∃ x, R.readout () p x = true ∧ counterexample.Adj q x

private theorem commonRejected : ¬ commonArena.Law commonBad := by
  intro h
  obtain ⟨x, hx, _⟩ := h 0 1 (by decide)
  exact Bool.noConfusion hx

def commonFamily : Registration commonArena (type_of% @counterexample_commonNeighbors) where
  actual := commonActual
  bridge := by simp only [commonActual, realize, decide_eq_true_eq]
  variation := ⟨by simpa only [commonActual, realize, decide_eq_true_eq] using
    counterexample_commonNeighbors, commonBad, commonRejected⟩
  sensitivity := sensitivity commonArena.Law commonActual commonBad commonRejected
  dependence := by
    intro i
    cases i
    exact ⟨0, 0, 1, by decide⟩

def commonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@counterexample_commonNeighbors) (Realization commonSignature) Unit Unit where
  unitName := .str ``counterexample_commonNeighbors "__information_unit"
  realizationName := ``commonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨commonArena⟩
  objectArena := .source ⟨commonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source commonArena ⟨commonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize commonSignature (fun _ p x => decide (counterexample.Adj p x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.LvWuTotalDominationRefutation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev exclusionSignature : Signature :=
  signature (Finset (Fin 11)) (fun _ => Fin 11) (fun _ => Finset (Fin 11))

private def exclusionActual : Realization exclusionSignature :=
  realize exclusionSignature (fun _ S x => selectedNeighbors counterexample S x) (fun e => nomatch e)

private def exclusionBad : Realization exclusionSignature :=
  realize exclusionSignature (fun _ _ _ => {0}) (fun e => nomatch e)

private abbrev exclusionArena : Arena where
  signature := exclusionSignature
  Law R := ∀ S : Finset (Fin 11), ¬ (∀ x : Fin 11, 1 ≤ (R.readout () S x).card ∧
      (selectedNeighbors counterexample S x).card ≤ 2)

private theorem exclusionRejected : ¬ exclusionArena.Law exclusionBad := by
  intro h
  apply h ∅
  intro x
  simp [exclusionBad, realize, selectedNeighbors]

def exclusionFamily : Registration exclusionArena (type_of% @counterexample_no_totalOneTwoSet) where
  actual := exclusionActual
  bridge := Iff.rfl
  variation := ⟨counterexample_no_totalOneTwoSet, exclusionBad, exclusionRejected⟩
  sensitivity := sensitivity exclusionArena.Law exclusionActual exclusionBad exclusionRejected
  dependence := by
    intro i
    cases i
    exact ⟨{0}, 0, 1, by decide⟩

def exclusionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@counterexample_no_totalOneTwoSet) (Realization exclusionSignature) Unit Unit where
  unitName := .str ``counterexample_no_totalOneTwoSet "__information_unit"
  realizationName := ``exclusionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exclusionArena⟩
  objectArena := .source ⟨exclusionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exclusionArena ⟨exclusionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exclusionSignature (fun _ S x => selectedNeighbors counterexample S x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.LvWuTotalDominationRefutation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Domination.LvWuTotalDominationRefutation
