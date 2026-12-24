import D5.S3.Combinatorics.Graph.CutComplex.FiveMixedNeighbors
import Reg.D5.S3.Combinatorics.Graph.CutComplex.FiveSameMinimum

/-! Source registration for the five-set exchange with unequal neighbor sets. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CutComplex.FiveMixedNeighbors

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.HexFour (DisconnectedSet NoFourCycle minimumNeighbors)
open _root_.HexFive (HasFiveCycleAt SameMinimumBefore SameMinimumExchange
  SizeThenLex exchange_mixed_neighbors)
open _root_.Reg.D5.S3.Combinatorics.Graph.CutComplex.FiveSameMinimum.ExchangeWitness

universe u

private theorem noFive : ¬ HasFiveCycleAt edge.{u} u0 := by
  rintro ⟨b, c, d, e, hdistinct, h1, h2, _⟩
  have hc := unique_neighbor h1.symm h2
  subst c
  simp at hdistinct

private theorem mixed_neighbors_ne :
    minimumNeighbors edge.{u} u0 mixed.val ≠ minimumNeighbors edge u0 late.val := by
  have hLate : minimumNeighbors edge u0 late.{u}.val = ∅ :=
    noNeighbors (by decide)
  rw [hLate, neighbors]
  intro h
  have ha : a ∈ mixed.{u}.val.filter (· = a) :=
    Finset.mem_filter.mpr ⟨by decide, rfl⟩
  exact Finset.notMem_empty _ (h ▸ ha)

private theorem mixed_no_exchange : ¬ SameMinimumExchange edge.{u} u0 mixed late := by
  rintro ⟨U, _, _, hbefore, x, hx, hdiff⟩
  have hst : mixed.{u}.val \ late.{u}.val = {a} := by decide
  have hx' : x ∈ mixed.{u}.val \ late.{u}.val := by
    simpa only [Finset.mem_sdiff] using hx
  rw [hst, Finset.mem_singleton] at hx'
  subst x
  have haU : a ∈ U.val := by
    have hmem := hdiff.symm ▸ Finset.mem_singleton_self a
    simp only [Finset.mem_sdiff] at hmem
    exact hmem.1
  have hpos : 0 < (minimumNeighbors edge u0 U.val).card :=
    Finset.card_pos.mpr ⟨a, by rw [neighbors]; exact Finset.mem_filter.mpr ⟨haU, rfl⟩⟩
  have hLate : minimumNeighbors edge u0 late.{u}.val = ∅ :=
    noNeighbors (by decide)
  unfold SameMinimumBefore at hbefore
  rw [hLate] at hbefore
  rcases hbefore with h | ⟨h, _⟩
  · rcases h with h | ⟨h, _⟩
    · simp at h
    · simp only [Finset.card_empty] at h
      omega
  · rw [h, Finset.card_empty] at hpos
    exact (Nat.lt_irrefl _ hpos)

noncomputable section

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ S => S.val) (fun e => nomatch e)

private abbrev law (R : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) [LinearOrder V] {v : V} {S T : DisconnectedSet G 5}
    [Fintype (G.neighborSet v)], v ∈ S.val → v ∈ T.val →
    minimumNeighbors G v S.val ≠ minimumNeighbors G v T.val →
    SameMinimumBefore G v (R.readout () ⟨V, G⟩ S) T.val →
    G.degree v ≤ 3 → NoFourCycle G → ¬ HasFiveCycleAt G v → SameMinimumExchange G v S T

private abbrev arena : Arena := ⟨signature.{u}, law⟩

private theorem sourceEquivalence :
    (type_of% (@exchange_mixed_neighbors.{u})) ↔ law actual.{u} :=
  Iff.rfl

private theorem rejected_law : ¬ law rejected.{u} := by
  intro h
  exact mixed_no_exchange (@h Vertex.{u} edge inferInstance u0 mixed late
    inferInstance (by decide) (by decide) mixed_neighbors_ne (rejected_before_late mixed)
    (degree_bound u0) noFour noFive)

def family : Registration arena.{u} (type_of% (@exchange_mixed_neighbors.{u})) where
  actual := actual
  bridge := sourceEquivalence
  variation := ⟨sourceEquivalence.mp (@exchange_mixed_neighbors.{u}), rejected, rejected_law⟩
  sensitivity := sensitivity law rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exchange_mixed_neighbors.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `HexFive.exchange_mixed_neighbors.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CutComplex.FiveMixedNeighbors.family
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
    owner := `D5.S3.Combinatorics.Graph.CutComplex.FiveMixedNeighbors
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "domain", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.CutComplex.FiveMixedNeighbors
