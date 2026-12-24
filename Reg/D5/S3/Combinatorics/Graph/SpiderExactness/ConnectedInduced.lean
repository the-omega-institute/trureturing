import D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced
open _root_.D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (sensitivity)
open SimpleGraph LeanInformationAudit
universe u
noncomputable section

namespace Cardinality
abbrev sig : Signature := _root_.Reg.Support.UniverseSingleReadout.signature
  (Type u) Finset (fun _ => Nat)
def actual : Realization sig.{u} := realize sig (fun _ _ s => s.card) (fun e => nomatch e)
def bad : Realization sig.{u} := realize sig (fun _ _ _ => 0) (fun e => nomatch e)
abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} [Fintype V] (hG : G.Connected)
    {k : Nat}, 0 < k → k ≤ Fintype.card V →
      ∃ s : Finset V, R.readout () V s = k ∧ (G.induce (s : Set V)).Connected
private theorem rejected : ¬ arena.{u}.Law bad := by
  intro h
  obtain ⟨s, hs, _⟩ := @h PUnit (⊤ : SimpleGraph PUnit) _ connected_top 1 (by decide) (by simp)
  exact Nat.zero_ne_one hs

def evidence : Registration arena.{u} (type_of% (@exists_finset_card_induce_connected.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_finset_card_induce_connected, bad, rejected⟩
  sensitivity := sensitivity arena.Law actual bad rejected
  dependence := by
    intro role
    cases role
    exact ⟨PUnit, ∅, {PUnit.unit}, by simp [actual, realize]⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0} (@exists_finset_card_induce_connected.{u})
    (Realization sig.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced.Cardinality.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced.Cardinality.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced,
    definition := none
    coordinates := #[0], readouts := #[{
      path := #["body","body","body","body","body","body","body","arg","body","fn","arg","fn","arg"], stateBinder := 7,
      functionOperand := false, stateOperand := none, booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]
end Cardinality

namespace Prefix
abbrev Params := Sigma fun V : Type u => Sigma fun _ : SimpleGraph V => Nat
abbrev sig : Signature := _root_.Reg.Support.UniverseSingleReadout.signature
  Params.{u} (fun p => Fin p.2.2 ↪ p.1) (fun p => SimpleGraph (Fin p.2.2))
def actual : Realization sig.{u} := realize sig (fun _ p e => p.2.1.comap e) (fun e => nomatch e)
def bad : Realization sig.{u} := realize sig (fun _ _ _ => ⊥) (fun e => nomatch e)
abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} [Fintype V] (hG : G.Connected)
    {n : Nat}, 0 < n → Fintype.card V = n + 1 →
    ∃ (e : Fin n ↪ V) (v : V), (R.readout () ⟨V, G, n⟩ e).Connected ∧ v ∉ Set.range e ∧
      (∀ x : V, x = v ∨ x ∈ Set.range e) ∧ ∃ i : Fin n, G.Adj v (e i)
private theorem rejected : ¬ arena.{u}.Law bad := by
  intro h
  obtain ⟨e,v,hconn,_,_,_⟩ := @h (ULift.{u} (Fin 3)) ⊤ _ connected_top 2 (by decide) (by simp)
  exact not_connected_bot hconn

private def embed (j : Fin 3) : Fin 2 ↪ ULift.{u} (Fin 3) :=
  (Fin.castLEEmb (by decide : 2 ≤ 3)).trans ((Equiv.addRight j).toEmbedding.trans Equiv.ulift.symm.toEmbedding)
-- The graph has just the edge between labels zero and one.
private def sample : SimpleGraph (ULift.{u} (Fin 3)) :=
  SimpleGraph.fromRel (fun a b => a.down = 0 ∧ b.down = 1)
private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro role
  cases role
  refine ⟨⟨ULift.{u} (Fin 3), sample, 2⟩, embed 0, embed 1, ?_⟩
  intro heq
  change sample.{u}.comap (embed 0) = sample.{u}.comap (embed 1) at heq
  have h : (sample.{u}.comap (embed 0)).Adj 0 1  := by simp [sample, embed, SimpleGraph.fromRel, SimpleGraph.comap]
  have h' : ¬ (sample.{u}.comap (embed 1)).Adj 0 1  := by simp [sample, embed, SimpleGraph.fromRel, SimpleGraph.comap]
  exact h' (heq ▸ h)
def evidence : Registration arena.{u} (type_of% (@exists_connected_prefix.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_connected_prefix, bad, rejected⟩
  sensitivity := sensitivity arena.Law actual bad rejected
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0} (@exists_connected_prefix.{u})
    (Realization sig.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced.Prefix.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced.Prefix.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p e => p.2.1.comap e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced,
    definition := none
    coordinates := #[0,1,4], readouts := #[{
      path := #["body","body","body","body","body","body","body","arg","body","arg","body","fn","arg","arg"], stateBinder := 7,
      functionOperand := false, stateOperand := none, booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]
end Prefix
end
end Reg.D5.S3.Combinatorics.Graph.SpiderExactness.ConnectedInduced
