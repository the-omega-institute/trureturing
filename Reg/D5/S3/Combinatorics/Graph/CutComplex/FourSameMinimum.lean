import D5.S3.Combinatorics.Graph.CutComplex.FourSameMinimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CutComplex.FourSameMinimum

open LeanInformationAudit
open _root_.HexFour (DisconnectedSet FirstDifference NoFourCycle SameMinimumBefore
  SameMinimumExchange TailBefore exchange_same_minimum minimumNeighbors minimumTail)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

private abbrev TestVertex := ULift.{u} (Fin 5)

private def earlySet : Finset TestVertex := {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}
private def lateSet : Finset TestVertex := {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨4⟩}

private theorem disconnected (W : Finset TestVertex.{u})
    (h0 : ⟨0⟩ ∈ W) (h1 : ⟨1⟩ ∈ W) :
    ¬ ((⊥ : SimpleGraph TestVertex.{u}).induce (↑W : Set TestVertex.{u})).Connected := by
  rw [SimpleGraph.induce_bot]
  intro h
  have heq := SimpleGraph.reachable_bot.mp (h.preconnected ⟨⟨0⟩, h0⟩ ⟨⟨1⟩, h1⟩)
  have hne : (⟨0⟩ : TestVertex.{u}) ≠ ⟨1⟩ := by decide
  exact hne (congrArg Subtype.val heq)

private def early : DisconnectedSet (⊥ : SimpleGraph TestVertex.{u}) 4 :=
  ⟨earlySet, by decide, disconnected _ (by decide) (by decide)⟩

private def late : DisconnectedSet (⊥ : SimpleGraph TestVertex.{u}) 4 :=
  ⟨lateSet, by decide, disconnected _ (by decide) (by decide)⟩

private theorem early_before_late :
    SameMinimumBefore (⊥ : SimpleGraph TestVertex.{u}) ⟨0⟩ earlySet lateSet := by
  have noNeighbors (W : Finset TestVertex.{u}) :
      minimumNeighbors (⊥ : SimpleGraph TestVertex.{u}) ⟨0⟩ W = ∅ := by
    simp [minimumNeighbors]
  have tail (W : Finset TestVertex.{u}) :
      minimumTail (⊥ : SimpleGraph TestVertex.{u}) ⟨0⟩ W = W.erase ⟨0⟩ := by
    ext x
    simp [minimumTail]
  unfold SameMinimumBefore
  rw [noNeighbors, noNeighbors, tail, tail]
  apply Or.inr ∘ Or.inr
  refine ⟨rfl, Or.inl ⟨by decide, ⟨⟨3⟩, by decide, ?_⟩⟩⟩
  intro y hy
  have hdiff : lateSet.{u}.erase ⟨0⟩ \ earlySet.{u}.erase ⟨0⟩ = {⟨4⟩} := by decide
  have hy' : y ∈ lateSet.{u}.erase ⟨0⟩ \ earlySet.{u}.erase ⟨0⟩ := by
    simpa only [Finset.mem_sdiff, Finset.mem_erase] using hy
  rw [hdiff, Finset.mem_singleton] at hy'
  subst y
  decide

noncomputable section

private abbrev exchangeSignature : Signature.{u + 1, u, 0, u, 0} where
  Params := Σ V : Type u, SimpleGraph V
  State p := DisconnectedSet p.2 4
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization exchangeSignature.{u} :=
  realize exchangeSignature (fun _ _ S => S.val) (fun e => nomatch e)

private def replacement {V : Type u} {G : SimpleGraph V}
    (S : DisconnectedSet G 4) : Finset V :=
  letI := Classical.decEq (Type u)
  if h : V = TestVertex.{u} then h.symm ▸ earlySet.{u} else S.val

private def rejected : Realization exchangeSignature.{u} :=
  realize exchangeSignature (fun _ _ S => replacement S) (fun e => nomatch e)

private abbrev law (R : Realization exchangeSignature.{u}) : Prop :=
  ∀ {V : Type u} [LinearOrder V] (G : SimpleGraph V) {v : V} {S T : DisconnectedSet G 4}
    [Fintype (G.neighborSet v)], v ∈ S.val → v ∈ T.val →
    SameMinimumBefore G v (R.readout () ⟨V, G⟩ S) T.val →
    G.degree v ≤ 3 → NoFourCycle G → SameMinimumExchange G v S T

private abbrev arena : Arena := ⟨exchangeSignature.{u}, law⟩

private theorem sourceEquivalence :
    (type_of% (@exchange_same_minimum.{u})) ↔ law actual.{u} :=
  Iff.rfl

private theorem rejected_law : ¬ law rejected.{u} := by
  classical
  intro h
  let G : SimpleGraph TestVertex.{u} := ⊥
  let v : TestVertex.{u} := ⟨0⟩
  let : Fintype (G.neighborSet v) := Fintype.ofFinite _
  have hDegree : G.degree v ≤ 3 := by
    change (⊥ : SimpleGraph TestVertex.{u}).degree v ≤ 3
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_bot, Finset.card_empty]
    decide
  have hNoFour : NoFourCycle G := by
    intro w x a b _ _ hAdj _ _ _
    exact hAdj
  have hm : v ∈ late.{u}.val := by decide
  have hBefore : SameMinimumBefore G v (rejected.{u}.readout () ⟨TestVertex.{u}, G⟩ late) late.val := by
    change SameMinimumBefore G v (replacement late) lateSet
    simpa [replacement] using early_before_late.{u}
  have result := @h TestVertex.{u} inferInstance G v late late inferInstance hm hm hBefore hDegree hNoFour
  obtain ⟨_, _, _, _, x, hx, _⟩ := result
  simp at hx

private theorem dependence : ObservationalDependence exchangeSignature.{u} actual := by
  intro role
  refine ⟨⟨TestVertex.{u}, ⊥⟩, early, late, ?_⟩
  change earlySet.{u} ≠ lateSet.{u}
  decide

private theorem sensitivity : Sensitivity arena.{u} actual := by
  constructor
  · intro i
    refine ⟨rejected, ?_, ?_, rejected_law⟩
    · intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

def family : Registration arena.{u} (type_of% (@exchange_same_minimum.{u})) where
  actual := actual
  bridge := sourceEquivalence
  variation := ⟨sourceEquivalence.mp (@exchange_same_minimum.{u}), rejected, rejected_law⟩
  sensitivity := sensitivity
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exchange_same_minimum.{u}) (Realization exchangeSignature.{u}) Unit Unit where
  unitName := `HexFour.exchange_same_minimum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CutComplex.FourSameMinimum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize exchangeSignature (fun _ _ S => S.val) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CutComplex.FourSameMinimum
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      -- The first set operand of the ordering hypothesis.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Combinatorics.Graph.CutComplex.FourSameMinimum
