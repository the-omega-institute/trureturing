import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
import Reg.Support.DependentFamily

/-! Source-bound observations for the rooted-product budget and table laws. -/

namespace Reg.D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable

open _root_.D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.checkUnivs false
set_option linter.style.longLine false

noncomputable section

universe u v

private abbrev Index := ULift.{u} Unit
private abbrev Vertex := ULift.{v} Unit
private def base : SimpleGraph Index.{u} := ⊥
private def factors (_ : Index.{u}) : SimpleGraph Vertex.{v} := ⊥
private def roots (_ : Index.{u}) : Vertex.{v} := ULift.up ()
private instance : DecidableRel base.{u}.Adj := fun _ _ => isFalse id
private instance (i : Index.{u}) : DecidableRel (factors.{u, v} i).Adj := fun _ _ => isFalse id

private theorem feasible_zero (S : Finset (Σ _ : Index.{u}, Vertex.{v})) :
    Feasible (rootedProduct base factors roots) 0 0 0 S :=
  ⟨fun _ _ _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩

private theorem one_le_entry :
    (1 : ℕ∞) ≤ adjacencyEntry (rootedProduct base.{u} factors.{u, v} roots) 1 0 1 := by
  apply le_iInf
  intro S
  have lower := S.property.2.2 ⟨ULift.up (), ULift.up ()⟩
  have bound := Finset.card_filter_le S.val
    (fun z => (rootedProduct base.{u} factors.{u, v} roots).Adj z ⟨ULift.up (), ULift.up ()⟩ ∨
      z = ⟨ULift.up (), ULift.up ()⟩)
  exact_mod_cast lower.trans bound

namespace Budget

private abbrev Parameters := Σ I : Type u, I → Type v

private abbrev signature : Signature where
  Params := Parameters.{u, v}
  State p := Finset (Σ i, p.2 i)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ _ S => S.card) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {I : Type u} {V : I → Type v} (G : SimpleGraph I)
    (H : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) [DecidableEq I] [∀ i, DecidableEq (V i)]
    [DecidableRel G.Adj] [∀ i, DecidableRel (H i).Adj] [Fintype I] [∀ i, Fintype (V i)]
    (k a b B : ℕ), a ≤ k → b ≤ k →
    ((∃ S : Finset (Σ i, V i),
      Feasible (rootedProduct G H r) k a b S ∧ R.readout () ⟨I, V⟩ S ≤ B) ↔
    (∃ Q : I → Row k, Compatible G a b Q ∧ (∑ i, rowCost (H i) (r i) (Q i)) ≤ (B : ℕ∞)))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have rows := (budget_iff base.{u} factors.{u, v} roots 0 0 0 0 le_rfl le_rfl).mp
    ⟨∅, feasible_zero ∅, Nat.le_refl 0⟩
  obtain ⟨_, _, impossible⟩ := (h base.{u} factors.{u, v} roots 0 0 0 0 le_rfl le_rfl).mpr rows
  exact (by decide : ¬ (1 : ℕ) ≤ 0) impossible

def family : Registration arena.{u, v} (type_of% @budget_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@budget_iff, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := by
    intro _
    refine ⟨⟨Index.{u}, fun _ => Vertex.{v}⟩, ∅, {⟨ULift.up (), ULift.up ()⟩}, ?_⟩
    change (∅ : Finset (Σ _ : Index.{u}, Vertex.{v})).card ≠
      ({⟨ULift.up (), ULift.up ()⟩} : Finset (Σ _ : Index.{u}, Vertex.{v})).card
    simp

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@budget_iff.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable.budget_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable.Budget.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 17
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Budget

namespace Entry

private abbrev Parameters :=
  Σ (I : Type u) (V : I → Type v) (G : SimpleGraph I) (H : ∀ i, SimpleGraph (V i))
    (_r : ∀ i, V i) (_decI : DecidableEq I) (_decV : ∀ i, DecidableEq (V i))
    (_decG : DecidableRel G.Adj) (_decH : ∀ i, DecidableRel (H i).Adj)
    (_finI : Fintype I) (_finV : ∀ i, Fintype (V i)) (_k : ℕ), ℕ

private abbrev signature : Signature where
  Params := Parameters.{u, v}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ∞
  Anchor := Empty
  finiteAnchor := inferInstance

private def readTable (p : Parameters.{u, v}) (b : ℕ) : ℕ∞ :=
  let ⟨I, V, G, H, r, decI, decV, decG, decH, finI, finV, k, a⟩ := p
  @tableEntry I V G H r decI decV decG decH finI finV k a b

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ p b => readTable p b) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {I : Type u} {V : I → Type v} (G : SimpleGraph I)
    (H : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) [decI : DecidableEq I]
    [decV : ∀ i, DecidableEq (V i)] [decG : DecidableRel G.Adj]
    [decH : ∀ i, DecidableRel (H i).Adj] [finI : Fintype I] [finV : ∀ i, Fintype (V i)]
    (k a b : ℕ), a ≤ k → b ≤ k →
    adjacencyEntry (rootedProduct G H r) k a b =
      R.readout () ⟨I, V, G, H, r, decI, decV, decG, decH, finI, finV, k, a⟩ b

private theorem entry_zero (k : ℕ)
    (h : Feasible (rootedProduct base.{u} factors.{u, v} roots) k 0 0 ∅) :
    adjacencyEntry (rootedProduct base.{u} factors.{u, v} roots) k 0 0 = 0 := by
  apply le_antisymm _ bot_le
  exact iInf_le_of_le ⟨∅, h⟩ (by simp)

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have impossible := h base.{u} factors.{u, v} roots 0 0 0 le_rfl le_rfl
  change adjacencyEntry (rootedProduct base.{u} factors.{u, v} roots) 0 0 0 = ⊤ at impossible
  rw [entry_zero 0 (feasible_zero ∅)] at impossible
  exact WithTop.zero_ne_top impossible

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  refine ⟨⟨Index.{u}, fun _ => Vertex.{v}, base, factors, roots, inferInstance,
    fun _ => inferInstance, inferInstance, inferInstance, inferInstance, fun _ => inferInstance,
    1, 0⟩, 0, 1, ?_⟩
  change tableEntry base.{u} factors.{u, v} roots.{u, v} 1 0 0 ≠
    tableEntry base.{u} factors.{u, v} roots.{u, v} 1 0 1
  rw [← adjacencyEntry_eq_tableEntry base.{u} factors.{u, v} roots.{u, v} 1 0 0 (by decide) (by decide),
    ← adjacencyEntry_eq_tableEntry base.{u} factors.{u, v} roots.{u, v} 1 0 1 (by decide) (by decide)]
  have emptyFeasible : Feasible (rootedProduct base.{u} factors.{u, v} roots) 1 0 0 ∅ :=
    ⟨by
      rintro ⟨i, x⟩ ⟨j, y⟩ hn
      have hij : i = j := Subsingleton.elim _ _
      subst j
      have hxy : x = y := Subsingleton.elim _ _
      subst y
      exact (hn rfl).elim, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  rw [entry_zero 1 emptyFeasible]
  exact ne_of_lt (lt_of_lt_of_le (by simp) one_le_entry.{u, v})

def family : Registration arena.{u, v} (type_of% @adjacencyEntry_eq_tableEntry.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adjacencyEntry_eq_tableEntry, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adjacencyEntry_eq_tableEntry.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable.adjacencyEntry_eq_tableEntry.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable.Entry.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p b => readTable p b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
    definition := none
    coordinates := #[0, 1, 2, 3, 4, 11, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Entry

end

end Reg.D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
