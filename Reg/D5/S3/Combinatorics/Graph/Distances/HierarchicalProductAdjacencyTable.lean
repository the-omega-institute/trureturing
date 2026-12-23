import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable
import Reg.Support.DependentFamily

/-! Source-bound observations for the hierarchical-product budget and table laws. -/

namespace Reg.D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable

open _root_.D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable
open _root_.D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
  (Feasible adjacencyEntry)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.checkUnivs false

noncomputable section

universe u v

private abbrev Vertex := ULift.{u} Unit
private abbrev Layer := ULift.{v} Unit
private def factor : SimpleGraph Vertex.{u} := ⊥
private def base : SimpleGraph Layer.{v} := ⊥
private instance : DecidableRel factor.{u}.Adj := fun _ _ => isFalse id
private instance : DecidableRel base.{v}.Adj := fun _ _ => isFalse id

private theorem feasible_empty (k : ℕ) :
    Feasible (hierarchicalProduct factor.{u} ∅ base.{v}) k 0 0 ∅ :=
  ⟨fun x y h => (h (Subsingleton.elim x y)).elim, fun _ => Nat.zero_le _,
    fun _ => Nat.zero_le _⟩

private theorem empty_entry (k : ℕ) :
    adjacencyEntry (hierarchicalProduct factor.{u} ∅ base.{v}) k 0 0 = 0 := by
  apply le_antisymm _ bot_le
  exact iInf_le_of_le ⟨∅, feasible_empty k⟩ (by simp)

private theorem one_le_entry :
    (1 : ℕ∞) ≤ adjacencyEntry (hierarchicalProduct factor.{u} ∅ base.{v}) 1 0 1 := by
  apply le_iInf
  intro S
  let x : Vertex.{u} × Layer.{v} := (ULift.up (), ULift.up ())
  have lower := S.property.2.2 x
  have bound := Finset.card_filter_le S.val
    (fun z => (hierarchicalProduct factor.{u} ∅ base.{v}).Adj z x ∨ z = x)
  exact_mod_cast lower.trans bound

namespace Budget

private abbrev Parameters := Σ _ : Type u, Type v

private abbrev signature : Signature where
  Params := Parameters.{u, v}
  State p := Finset (p.1 × p.2)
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
  Law R := ∀ {V : Type u} {I : Type v} [DecidableEq V] [DecidableEq I]
    (G : SimpleGraph V) (U : Finset V) (H : SimpleGraph I)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [Fintype V] [Fintype I]
    (k a b B : ℕ), a ≤ k → b ≤ k →
    ((∃ S : Finset (V × I),
      Feasible (hierarchicalProduct G U H) k a b S ∧ R.readout () ⟨V, I⟩ S ≤ B) ↔
    (∃ Q : I → Row (Class U) k, Compatible H a b Q ∧ (∑ i, rowCost G U (Q i)) ≤ (B : ℕ∞)))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have rows := (budget_iff factor.{u} ∅ base.{v} 0 0 0 0 le_rfl le_rfl).mp
    ⟨∅, feasible_empty 0, Nat.le_refl 0⟩
  obtain ⟨_, _, impossible⟩ := (h factor.{u} ∅ base.{v} 0 0 0 0 le_rfl le_rfl).mpr rows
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
    refine ⟨⟨Vertex.{u}, Layer.{v}⟩, ∅, {(ULift.up (), ULift.up ())}, ?_⟩
    change (∅ : Finset (Vertex.{u} × Layer.{v})).card ≠
      ({(ULift.up (), ULift.up ())} : Finset (Vertex.{u} × Layer.{v})).card
    simp

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@budget_iff.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable.budget_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable.Budget.family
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
    owner := `D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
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
  Σ (V : Type u) (I : Type v) (_decV : DecidableEq V) (_decI : DecidableEq I)
    (G : SimpleGraph V) (_U : Finset V) (H : SimpleGraph I) (_decG : DecidableRel G.Adj)
    (_decH : DecidableRel H.Adj) (_finV : Fintype V) (_finI : Fintype I) (_k : ℕ), ℕ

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
  let ⟨V, I, decV, decI, G, U, H, decG, decH, finV, finI, k, a⟩ := p
  @tableEntry V I decV decI G U H decG decH finV finI k a b

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ p b => readTable p b) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {V : Type u} {I : Type v} [decV : DecidableEq V] [decI : DecidableEq I]
    (G : SimpleGraph V) (U : Finset V) (H : SimpleGraph I)
    [decG : DecidableRel G.Adj] [decH : DecidableRel H.Adj] [finV : Fintype V] [finI : Fintype I]
    (k a b : ℕ), a ≤ k → b ≤ k →
    adjacencyEntry (hierarchicalProduct G U H) k a b =
      R.readout () ⟨V, I, decV, decI, G, U, H, decG, decH, finV, finI, k, a⟩ b

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have impossible := h factor.{u} ∅ base.{v} 0 0 0 le_rfl le_rfl
  change adjacencyEntry (hierarchicalProduct factor.{u} ∅ base.{v}) 0 0 0 = ⊤ at impossible
  rw [empty_entry] at impossible
  exact WithTop.zero_ne_top impossible

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  refine ⟨⟨Vertex.{u}, Layer.{v}, inferInstance, inferInstance, factor, ∅, base,
    inferInstance, inferInstance, inferInstance, inferInstance, 1, 0⟩, 0, 1, ?_⟩
  change tableEntry factor.{u} ∅ base.{v} 1 0 0 ≠ tableEntry factor.{u} ∅ base.{v} 1 0 1
  rw [← adjacencyEntry_eq_tableEntry factor.{u} ∅ base.{v} 1 0 0 (by decide) (by decide),
    ← adjacencyEntry_eq_tableEntry factor.{u} ∅ base.{v} 1 0 1 (by decide) (by decide), empty_entry]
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
    `D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable.adjacencyEntry_eq_tableEntry.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable.Entry.family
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
    owner := `D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable
    definition := none
    coordinates := #[0, 1, 4, 5, 6, 11, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Entry

end

end Reg.D5.S3.Combinatorics.Graph.Distances.HierarchicalProductAdjacencyTable
