import D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Order
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound audit of the singleton on the right of the ridge equation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Order

open _root_.LadderCut3Order (DisconnectedTriple LocalFacts exists_ordered_disconnected_triples)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Type u) (fun V => V) (fun V => Finset V)

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ w => {w}) (fun a => nomatch a)

private def empty : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [LinearOrder V] {G : SimpleGraph V} {E : Finset V}
    {block promoted first : V} [Fintype V], LocalFacts G first block promoted E →
    ∃ (length : ℕ) (triples : Fin length ≃ DisconnectedTriple G), 0 < length ∧
      ∀ ⦃i j : Fin length⦄, i < j →
        ∃ l < j, ∃ w ∈ (triples j).valᶜ \ (triples i).valᶜ,
          (triples j).valᶜ \ (triples l).valᶜ = R.readout () V w

-- The tree has edges 0–1, 0–2, 0–3, and 1–4.
private def adjacent (x y : Fin 5) : Prop :=
  (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (y = 0 ∧ (x = 1 ∨ x = 2 ∨ x = 3)) ∨
    (x = 1 ∧ y = 4) ∨ (x = 4 ∧ y = 1)

private instance (x y : Fin 5) : Decidable (adjacent x y) := by
  unfold adjacent
  infer_instance

private abbrev ModelVertex := ULift.{u} (Fin 5)

private abbrev vertex (i : Fin 5) : ModelVertex.{u} := ULift.up i

private def modelGraph : SimpleGraph ModelVertex.{u} where
  Adj x y := adjacent x.down y.down
  symm := ⟨fun {x y} h => (by decide : ∀ a b : Fin 5, adjacent a b → adjacent b a) x.down y.down h⟩
  loopless := ⟨fun x => (by decide : ∀ a : Fin 5, ¬ adjacent a a) x.down⟩

private instance (x y : ModelVertex.{u}) : Decidable (modelGraph.Adj x y) :=
  inferInstanceAs (Decidable (adjacent x.down y.down))

private def exceptional : Finset ModelVertex.{u} := {vertex 1, vertex 2, vertex 3}

private def secondSet : Finset ModelVertex.{u} := {vertex 2, vertex 3, vertex 4}

private def neighbors (x : ModelVertex.{u}) : Finset ModelVertex.{u} :=
  Finset.univ.filter (modelGraph.Adj x)

private theorem modelFacts :
    LocalFacts modelGraph.{u} (vertex 0) (vertex 1) (vertex 2) exceptional := by
  refine
    { exceptional_card := by decide
      exceptional_neighbors := by decide
      exceptional_independent := ?_
      exceptional_least := ?_
      promoted_mem := by decide
      promoted_ne_block := by decide
      promoted_misses := ?_
      neighbors_cover := ?_
      earlier_neighbor := ?_
      unique_full_neighbor := ?_ }
  · intro x y hx hy
    exact (by decide : ∀ x y : ModelVertex.{u},
      x ∈ exceptional → y ∈ exceptional → ¬ modelGraph.Adj x y) x y hx hy
  · refine ⟨by decide, ?_⟩
    intro x hx
    exact (by decide : ∀ x : ModelVertex.{u}, x ∈ exceptional → vertex 1 ≤ x) x hx
  · intro x hx hAdj
    exact (by decide : ∀ x : ModelVertex.{u},
      vertex 1 < x → modelGraph.Adj (vertex 1) x → ¬ modelGraph.Adj (vertex 2) x) x hx hAdj
  · intro x
    refine ⟨neighbors x, (by decide : ∀ x : ModelVertex.{u}, (neighbors x).card ≤ 3) x, ?_⟩
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
  · intro x hx
    exact (by decide : ∀ x : ModelVertex.{u}, x ≠ vertex 0 →
      ∃ y : ModelVertex.{u}, y < x ∧ modelGraph.Adj x y) x hx
  · intro x hx
    exact (by decide : ∀ x : ModelVertex.{u},
      (∀ y ∈ exceptional, modelGraph.Adj x y) → x = vertex 0) x hx

private theorem disconnectedOfIsolated {T : Finset ModelVertex.{u}}
    (h₂ : vertex 2 ∈ T) (h₃ : vertex 3 ∈ T)
    (isolated : ∀ x ∈ T, ¬ modelGraph.Adj (vertex 2) x) :
    ¬ (modelGraph.induce (↑T : Set ModelVertex.{u})).Connected := by
  intro connected
  let a : (↑T : Set ModelVertex.{u}) := ⟨vertex 2, h₂⟩
  let b : (↑T : Set ModelVertex.{u}) := ⟨vertex 3, h₃⟩
  have hne : a ≠ b := fun h =>
    (by decide : (vertex 2 : ModelVertex.{u}) ≠ vertex 3) (congrArg Subtype.val h)
  obtain ⟨x, hx⟩ := (connected a b).nonempty_neighborSet_left hne
  exact isolated x.val x.property (show modelGraph.Adj (vertex 2) x.val from hx)

private def firstTriple : DisconnectedTriple modelGraph.{u} :=
  ⟨exceptional, by decide, disconnectedOfIsolated (by decide) (by decide) (by decide)⟩

private def secondTriple : DisconnectedTriple modelGraph.{u} :=
  ⟨secondSet, by decide, disconnectedOfIsolated (by decide) (by decide) (by decide)⟩

private theorem modelTriplesNe : firstTriple.{u} ≠ secondTriple.{u} := by
  intro h
  have hFirst : (vertex 1 : ModelVertex.{u}) ∈ firstTriple.val := by decide
  have hSecond : (vertex 1 : ModelVertex.{u}) ∉ secondTriple.val := by decide
  exact hSecond (h ▸ hFirst)

private theorem emptyRejected : ¬ arena.{u}.Law empty.{u} := by
  intro h
  obtain ⟨length, triples, _, ridge⟩ := h (V := ModelVertex.{u}) modelFacts
  let i := triples.symm firstTriple
  let j := triples.symm secondTriple
  have hij : i ≠ j := fun he => modelTriplesNe (triples.symm.injective he)
  have rejectsPair (a b : Fin length) (hab : a < b) : False := by
    let : DecidableEq ModelVertex.{u} := fun x y => LinearOrder.toDecidableEq x y
    obtain ⟨l, hl, _, _, eq⟩ := ridge hab
    have differenceEmpty : (triples b).valᶜ \ (triples l).valᶜ = ∅ := eq
    have subset : (triples l).val ⊆ (triples b).val :=
      Finset.compl_subset_compl.mp (Finset.sdiff_eq_empty_iff_subset.mp differenceEmpty)
    have cardLe : (triples b).val.card ≤ (triples l).val.card := by
      rw [(triples b).property.1, (triples l).property.1]
    exact hl.ne (triples.injective (Subtype.ext (Finset.eq_of_subset_of_card_le subset cardLe)))
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact rejectsPair i j hlt
  · exact hij he
  · exact rejectsPair j i hgt

def evidence : Registration arena.{u} (type_of% (@exists_ordered_disconnected_triples.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_ordered_disconnected_triples.{u}, empty, emptyRejected⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual empty emptyRejected
  dependence := by
    intro _
    refine ⟨ModelVertex.{u}, vertex 2, vertex 3, ?_⟩
    change ({vertex 2} : Finset ModelVertex.{u}) ≠ {vertex 3}
    exact fun h => (by decide : (vertex 2 : ModelVertex.{u}) ≠ vertex 3) (Finset.singleton_inj.mp h)

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@exists_ordered_disconnected_triples.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `LadderCut3Order.exists_ordered_disconnected_triples.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Order.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => {w}) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Order
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Through length, triples, the exchange implication, then l and w.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "body", "arg", "body", "body", "body",
        "arg", "body", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.LadderCut.LadderCut3Order
