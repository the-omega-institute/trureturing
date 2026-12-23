import D5.S3.Combinatorics.Graph.CutComplex.FiveSameMinimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source registrations for the five-set decomposition and fixed-neighbor exchange. -/

set_option autoImplicit false

set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CutComplex.FiveSameMinimum

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.HexFour (DisconnectedSet NoFourCycle minimumNeighbors minimumTail)
open _root_.HexFive (minimumContacts minimumFree freeRank SameMinimumBefore
  SameMinimumExchange Touches reconstruct_free exchange_same_neighbors)

universe u

namespace ExchangeWitness
abbrev Vertex := ULift.{u} (Fin 7)
def u0 : Vertex := ⟨0⟩
def a : Vertex := ⟨1⟩
private def isolated : Vertex := ⟨2⟩
def earlySet : Finset Vertex := {⟨0⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩}
def lateSet : Finset Vertex := {⟨0⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨6⟩}
private def mixedSet : Finset Vertex := {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩}

def edge : SimpleGraph Vertex where
  Adj x y := (x = u0 ∧ y = a) ∨ (x = a ∧ y = u0)
  symm := ⟨by intro x y h; rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
              · exact Or.inr ⟨hy, hx⟩
              · exact Or.inl ⟨hy, hx⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact (by decide : u0.{u} ≠ a) (hx.symm.trans hy)
    · exact (by decide : a.{u} ≠ u0) (hx.symm.trans hy)⟩

instance : DecidableRel edge.Adj := fun x y =>
  inferInstanceAs (Decidable ((x = u0 ∧ y = a) ∨ (x = a ∧ y = u0)))

theorem unique_neighbor {x y z : Vertex.{u}} (hy : edge.Adj x y) (hz : edge.Adj x z) : y = z := by
  rcases hy with ⟨h0, hy⟩ | ⟨h1, hy⟩ <;>
    rcases hz with ⟨hx, hz⟩ | ⟨hx, hz⟩
  · exact hy.trans hz.symm
  · exact False.elim ((by decide : u0.{u} ≠ a) (h0.symm.trans hx))
  · exact False.elim ((by decide : a.{u} ≠ u0) (h1.symm.trans hx))
  · exact hy.trans hz.symm

theorem degree_bound (x : Vertex.{u}) : edge.degree x ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply le_trans (Finset.card_le_card (t := {u0, a}) ?_) (by decide)
  intro y hy
  rcases (edge.mem_neighborFinset x y).mp hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem noFour : NoFourCycle edge.{u} := by
  intro w x a b _ hab hwa _ hwb _
  exact hab (unique_neighbor hwa hwb)

private theorem disconnected (T : Finset Vertex.{u}) (h0 : u0 ∈ T)
    (hi : isolated ∈ T) : ¬ (edge.induce (↑T : Set Vertex)).Connected := by
  intro h
  have hne : (⟨isolated, hi⟩ : (↑T : Set Vertex)) ≠ ⟨u0, h0⟩ := by
    intro same
    exact (by decide : isolated ≠ u0) (congrArg Subtype.val same)
  obtain ⟨v, hv⟩ := (h ⟨isolated, hi⟩ ⟨u0, h0⟩).nonempty_neighborSet_left hne
  change edge.Adj isolated v.val at hv
  rcases hv with ⟨h2, _⟩ | ⟨h2, _⟩
  · exact (by decide : isolated ≠ u0) h2
  · exact (by decide : isolated ≠ a) h2

def early : DisconnectedSet edge.{u} 5 :=
  ⟨earlySet, by decide, disconnected _ (by decide) (by decide)⟩
def late : DisconnectedSet edge.{u} 5 :=
  ⟨lateSet, by decide, disconnected _ (by decide) (by decide)⟩
def mixed : DisconnectedSet edge.{u} 5 :=
  ⟨mixedSet, by decide, disconnected _ (by decide) (by decide)⟩

theorem adj_iff {x : Vertex.{u}} : edge.Adj u0 x ↔ x = a := by
  change (u0 = u0 ∧ x = a) ∨ (u0 = a ∧ x = u0) ↔ _
  simp [show u0.{u} ≠ a by decide]

theorem neighbors (T : Finset Vertex.{u}) :
    minimumNeighbors edge u0 T = T.filter (· = a) := by
  classical
  ext x
  simp [minimumNeighbors, adj_iff]

theorem noNeighbors {T : Finset Vertex.{u}} (ha : a ∉ T) :
    minimumNeighbors edge u0 T = ∅ := by
  classical
  ext x
  simp only [neighbors, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨hx, rfl⟩
  exact ha hx

private theorem contacts {T : Finset Vertex.{u}} (ha : a ∉ T) :
    minimumContacts edge u0 T = ∅ := by
  classical
  simp [minimumContacts, noNeighbors ha, Touches]

private theorem free {T : Finset Vertex.{u}} (ha : a ∉ T) :
    minimumFree edge u0 T = T.erase u0 := by
  classical
  ext x
  simp only [minimumFree, minimumTail, noNeighbors ha, Touches, Finset.notMem_empty,
    false_and, exists_false, not_false_eq_true, Finset.filter_true, Finset.mem_filter,
    adj_iff]
  constructor
  · rintro ⟨hx, _⟩
    simpa only [Finset.mem_erase] using hx
  · intro hx
    have hx' : x ∈ T.erase u0 := by simpa only [Finset.mem_erase] using hx
    refine ⟨by simpa only [Finset.mem_erase] using hx, ?_⟩
    intro h
    subst x
    exact ha (Finset.mem_of_mem_erase hx')

theorem early_before_late : SameMinimumBefore edge.{u} u0 earlySet lateSet := by
  have he : a ∉ earlySet.{u} := by decide
  have ht : a ∉ lateSet.{u} := by decide
  unfold SameMinimumBefore
  rw [noNeighbors he, noNeighbors ht, contacts he, contacts ht, free he, free ht]
  apply Or.inr
  refine ⟨rfl, Or.inr ⟨rfl, ⟨⟨5⟩, by decide, ?_⟩⟩⟩
  intro x hx
  have hd : lateSet.{u}.erase u0 \ earlySet.{u}.erase u0 = {⟨6⟩} := by decide
  have hx' : x ∈ lateSet.{u}.erase u0 \ earlySet.{u}.erase u0 := by
    simpa only [Finset.mem_sdiff, Finset.mem_erase] using hx
  rw [hd, Finset.mem_singleton] at hx'
  subst x
  simp only [freeRank, Finset.card_empty, Nat.zero_ne_one, false_and, ite_false]
  decide

end ExchangeWitness

noncomputable section

namespace Reconstruction

private abbrev signature : Signature.{u + 1, u, 0, u, 0} where
  Params := Type u
  State := Finset
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := Finset
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ T => T) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev law (R : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) [LinearOrder V] {v : V} {T : Finset V}, v ∈ T →
    R.readout () V T = insert v (minimumNeighbors G v T ∪ minimumContacts G v T) ∪
      minimumFree G v T

private abbrev arena : Arena := ⟨signature.{u}, law⟩

private theorem sourceEquivalence : (type_of% (@reconstruct_free.{u})) ↔ law actual.{u} :=
  Iff.rfl

private theorem rejected_law : ¬ law rejected.{u} := by
  intro h
  let v : ExchangeWitness.Vertex.{u} := ExchangeWitness.u0
  let order : LinearOrder ExchangeWitness.Vertex.{u} := inferInstance
  let G : SimpleGraph ExchangeWitness.Vertex.{u} := ⊥
  have hv : v ∈ ({v} : Finset ExchangeWitness.Vertex.{u}) := by simp
  have hEmpty := @h ExchangeWitness.Vertex.{u} G order v {v} hv
  have hActual := @reconstruct_free ExchangeWitness.Vertex.{u} G order v {v} hv
  exact Finset.empty_ne_singleton v (hEmpty.trans hActual.symm)

private theorem sensitivity : Sensitivity arena.{u} actual := by
  constructor
  · intro i
    exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
      funext (fun e => nomatch e), rejected_law⟩
  · intro e
    exact nomatch e

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let v : ExchangeWitness.Vertex.{u} := ExchangeWitness.u0
  refine ⟨ExchangeWitness.Vertex.{u}, ∅, {v}, ?_⟩
  change (∅ : Finset ExchangeWitness.Vertex.{u}) ≠ {v}
  exact Finset.empty_ne_singleton v

def family : Registration arena.{u} (type_of% (@reconstruct_free.{u})) where
  actual := actual
  bridge := sourceEquivalence
  variation := ⟨sourceEquivalence.mp (@reconstruct_free.{u}), rejected, rejected_law⟩
  sensitivity := sensitivity
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reconstruct_free.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `HexFive.reconstruct_free.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CutComplex.FiveSameMinimum.Reconstruction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ T => T) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CutComplex.FiveSameMinimum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reconstruction

namespace ExchangeWitness

abbrev signature : Signature.{u + 1, u, 0, u, 0} where
  Params := Σ V : Type u, SimpleGraph V
  State p := DisconnectedSet p.2 5
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def replacement {V : Type u} {G : SimpleGraph V}
    (S : DisconnectedSet G 5) : Finset V :=
  letI := Classical.decEq (Type u)
  if h : V = Vertex.{u} then h.symm ▸ earlySet.{u} else S.val

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ S => replacement S) (fun e => nomatch e)

theorem rejected_before_late (S : DisconnectedSet edge.{u} 5) :
    SameMinimumBefore edge u0 (rejected.{u}.readout () ⟨Vertex.{u}, edge⟩ S) late.val := by
  change SameMinimumBefore edge u0 (replacement S) lateSet
  simpa [replacement] using early_before_late.{u}

theorem dependence : ObservationalDependence signature.{u}
    (realize signature (fun _ _ S => S.val) (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨Vertex.{u}, edge⟩, early, late, ?_⟩
  change earlySet.{u} ≠ lateSet.{u}
  decide

theorem sensitivity (law : Realization signature.{u} → Prop) (hbad : ¬ law rejected.{u}) :
    Sensitivity ⟨signature.{u}, law⟩
      (realize signature (fun _ _ S => S.val) (fun e => nomatch e)) := by
  constructor
  · intro i
    exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
      funext (fun e => nomatch e), hbad⟩
  · intro e
    exact nomatch e

end ExchangeWitness

namespace FixedNeighbors

open ExchangeWitness (signature)

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ S => S.val) (fun e => nomatch e)

private abbrev law (R : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) [LinearOrder V] [Fintype V] [DecidableRel G.Adj]
    {v : V} {S T : DisconnectedSet G 5}, v ∈ S.val → v ∈ T.val →
    minimumNeighbors G v S.val = minimumNeighbors G v T.val →
    SameMinimumBefore G v (R.readout () ⟨V, G⟩ S) T.val →
    (∀ x : V, G.degree x ≤ 3) → NoFourCycle G → SameMinimumExchange G v S T

private abbrev arena : Arena := ⟨signature.{u}, law⟩

private theorem sourceEquivalence :
    (type_of% (@exchange_same_neighbors.{u})) ↔ law actual.{u} :=
  Iff.rfl

private theorem rejected_law : ¬ law ExchangeWitness.rejected.{u} := by
  intro h
  open ExchangeWitness in
  have result := @h Vertex.{u} edge inferInstance inferInstance inferInstance
    u0 late late (by decide) (by decide) rfl (rejected_before_late late) degree_bound noFour
  obtain ⟨_, _, _, _, x, hx, _⟩ := result
  simp at hx

def family : Registration arena.{u} (type_of% (@exchange_same_neighbors.{u})) where
  actual := actual
  bridge := sourceEquivalence
  variation := ⟨sourceEquivalence.mp (@exchange_same_neighbors.{u}),
    ExchangeWitness.rejected, rejected_law⟩
  sensitivity := ExchangeWitness.sensitivity law rejected_law
  dependence := ExchangeWitness.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exchange_same_neighbors.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `HexFive.exchange_same_neighbors.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CutComplex.FiveSameMinimum.FixedNeighbors.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => S.val) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CutComplex.FiveSameMinimum
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "domain", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedNeighbors

end

end Reg.D5.S3.Combinatorics.Graph.CutComplex.FiveSameMinimum
