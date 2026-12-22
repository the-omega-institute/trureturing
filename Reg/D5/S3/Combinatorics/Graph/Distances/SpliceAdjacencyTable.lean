import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable
import Reg.Support.DependentFamily

/-! Source-bound observations for splice feasibility, budget and table entries. -/

namespace Reg.D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable

open _root_.D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable
open _root_.D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable
  (Feasible adjacencyEntry Row rowCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.checkUnivs false
set_option linter.style.longLine false

noncomputable section

universe u v

private abbrev Index := ULift.{u} Unit
private abbrev Factor (_ : Index.{u}) := ULift.{v} Unit
private def graphs (i : Index.{u}) : SimpleGraph (Factor.{u, v} i) := ⊥
private def roots (i : Index.{u}) : Factor.{u, v} i := ULift.up ()
private instance (i : Index.{u}) : DecidableRel (graphs.{u, v} i).Adj := fun _ _ => isFalse id

private abbrev SpliceVertex := Vertex roots.{u, v}

private theorem vertex_eq_root (x : SpliceVertex.{u, v}) : x = none := by
  cases x with
  | none => rfl
  | some z => exact (z.2.property (Subsingleton.elim _ _)).elim

private theorem feasible_empty : Feasible (splice graphs.{u, v} roots) 1 0 0 ∅ :=
  ⟨fun x y h => (h ((vertex_eq_root x).trans (vertex_eq_root y).symm)).elim,
    fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩

private theorem feasible_root : Feasible (splice graphs.{u, v} roots) 1 0 1 {none} := by
  refine ⟨fun x y h => (h ((vertex_eq_root x).trans (vertex_eq_root y).symm)).elim,
    fun _ => Nat.zero_le _, ?_⟩
  intro x
  rw [vertex_eq_root x]
  exact Finset.one_le_card.mpr ⟨none, Finset.mem_filter.mpr ⟨by simp, Or.inr rfl⟩⟩

private abbrev GraphParameters :=
  Σ (I : Type u) (V : I → Type v) (H : ∀ i, SimpleGraph (V i))
    (_r : ∀ i, V i) (_decI : DecidableEq I) (_decV : ∀ i, DecidableEq (V i))
    (_decH : ∀ i, DecidableRel (H i).Adj) (_finI : Fintype I)
    (_finV : ∀ i, Fintype (V i)), ℕ

private def exampleParameters : GraphParameters.{u, v} :=
  ⟨Index, Factor, graphs, roots, inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, inferInstance, fun _ => inferInstance, 1⟩

private theorem different_rows :
    profiles graphs.{u, v} roots 1 (fun _ => ∅) ≠
      profiles graphs.{u, v} roots 1 (fun i => {roots i}) := by
  intro equal
  have h := congrArg (fun Q : Index.{u} → Row 1 => (Q (ULift.up ())).root) equal
  simp [profiles, _root_.D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable.signature] at h

private theorem restrict_empty :
    restrictSet roots.{u, v} (∅ : Finset SpliceVertex) = fun _ => ∅ := by
  funext i
  ext x
  simp [restrictSet]

private theorem restrict_root :
    restrictSet roots.{u, v} ({none} : Finset SpliceVertex) = fun i => {roots i} := by
  funext i
  ext x
  have hx : x = roots i := Subsingleton.elim _ _
  subst x
  simp [restrictSet, vertex, roots]

private theorem empty_entry :
    adjacencyEntry (splice graphs.{u, v} roots) 1 0 0 = 0 := by
  apply le_antisymm _ bot_le
  exact iInf_le_of_le ⟨∅, feasible_empty⟩ (by simp)

private theorem positive_entry :
    (1 : ℕ∞) ≤ adjacencyEntry (splice graphs.{u, v} roots) 1 0 1 := by
  apply le_iInf
  intro S
  exact_mod_cast (S.property.2.2 none).trans (Finset.card_filter_le _ _)

namespace Local

private abbrev signature : Signature where
  Params := GraphParameters.{u, v}
  State p := ∀ i, Finset (p.2.1 i)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1 → Row p.2.2.2.2.2.2.2.2.2
  Anchor := Empty
  finiteAnchor := inferInstance

private def readProfiles (p : GraphParameters.{u, v}) (A : signature.State p) :
    signature.Output () p :=
  let ⟨_, _, H, r, _, decV, decH, _, finV, k⟩ := p
  @profiles _ _ H r decV decH finV k A

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ p A => readProfiles p A) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ p _ => readProfiles p (fun _ => ∅)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {I : Type u} {V : I → Type v} (H : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)
    [decI : DecidableEq I] [decV : ∀ i, DecidableEq (V i)] [decH : ∀ i, DecidableRel (H i).Adj]
    [finI : Fintype I] [finV : ∀ i, Fintype (V i)] (e : Bool) (A : ∀ i, Finset (V i)),
    (∀ i, r i ∈ A i ↔ e = true) → ∀ {k a b : ℕ}, 0 < k → a ≤ k → b ≤ k →
    (Feasible (splice H r) k a b (assemble r e A) ↔
      Compatible a b e (R.readout () ⟨I, V, H, r, decI, decV, decH, finI, finV, k⟩ A))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have selected : assemble roots.{u, v} true (fun i => {roots i}) = {none} := by
    ext x
    rw [vertex_eq_root x]
    simp [assemble]
  have feasible := feasible_root.{u, v}
  rw [← selected] at feasible
  have compatible := (h graphs.{u, v} roots true (fun i => {roots i})
    (by simp) (by decide : 0 < 1) (by decide : 0 ≤ 1) (by decide : 1 ≤ 1)).mp feasible
  have wrongBit := compatible.1 (ULift.up ())
  change (profiles graphs.{u, v} roots 1 (fun _ => ∅) (ULift.up ())).root = true at wrongBit
  simp [profiles, _root_.D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable.signature] at wrongBit

def family : Registration arena.{u, v} (type_of% @feasible_iff_compatible.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_iff_compatible, rejected, rejected_law⟩
  sensitivity := ⟨fun role => ⟨rejected, fun other h => (h (Subsingleton.elim other role)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := fun _ => ⟨exampleParameters, fun _ => ∅, fun i => {roots i}, different_rows⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@feasible_iff_compatible.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable.feasible_iff_compatible.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable.Local.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p A => readProfiles p A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable
    definition := none
    coordinates := #[0, 1, 2, 3, 12]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Local

namespace Restricted

private abbrev signature : Signature where
  Params := GraphParameters.{u, v}
  State p := Finset (Vertex p.2.2.2.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1 → Row p.2.2.2.2.2.2.2.2.2
  Anchor := Empty
  finiteAnchor := inferInstance

private def readProfiles (p : GraphParameters.{u, v}) (S : signature.State p) :
    signature.Output () p :=
  let ⟨_, _, H, r, decI, decV, decH, _, finV, k⟩ := p
  @profiles _ _ H r decV decH finV k (@restrictSet _ _ r decI decV finV S)

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ p S => readProfiles p S) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ p _ => readProfiles p ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {I : Type u} {V : I → Type v} (H : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)
    [decI : DecidableEq I] [decV : ∀ i, DecidableEq (V i)] [decH : ∀ i, DecidableRel (H i).Adj]
    [finI : Fintype I] [finV : ∀ i, Fintype (V i)] (S : Finset (Vertex r)) {k a b : ℕ},
    0 < k → a ≤ k → b ≤ k →
    (Feasible (splice H r) k a b S ↔
      Compatible a b (decide (none ∈ S)) (R.readout () ⟨I, V, H, r, decI, decV, decH, finI, finV, k⟩ S))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have compatible := (h graphs.{u, v} roots {none}
    (by decide : 0 < 1) (by decide : 0 ≤ 1) (by decide : 1 ≤ 1)).mp feasible_root.{u, v}
  have wrongBit := compatible.1 (ULift.up ())
  change (profiles graphs.{u, v} roots 1 (restrictSet roots ∅) (ULift.up ())).root = true at wrongBit
  rw [restrict_empty] at wrongBit
  simp [profiles, _root_.D5.S3.Combinatorics.Graph.Distances.RootedProductAdjacencyTable.signature] at wrongBit

def family : Registration arena.{u, v} (type_of% @feasible_iff_restricted_rows.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_iff_restricted_rows, rejected, rejected_law⟩
  sensitivity := ⟨fun role => ⟨rejected, fun other h => (h (Subsingleton.elim other role)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨exampleParameters, ∅, {none}, ?_⟩
    change profiles graphs.{u, v} roots 1 (restrictSet roots ∅) ≠
      profiles graphs.{u, v} roots 1 (restrictSet roots {none})
    rw [restrict_empty, restrict_root]
    exact different_rows

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@feasible_iff_restricted_rows.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable.feasible_iff_restricted_rows.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable.Restricted.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p S => readProfiles p S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable
    definition := none
    coordinates := #[0, 1, 2, 3, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Restricted

namespace Budget

private abbrev Parameters := Σ (I : Type u) (V : I → Type v), ∀ i, V i

private abbrev signature : Signature where
  Params := Parameters.{u, v}
  State p := Finset (Vertex p.2.2)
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
  Law R := ∀ {I : Type u} {V : I → Type v} (H : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)
    [DecidableEq I] [∀ i, DecidableEq (V i)] [∀ i, DecidableRel (H i).Adj]
    [Fintype I] [∀ i, Fintype (V i)] (k a b B : ℕ), 0 < k → a ≤ k → b ≤ k →
    ((∃ S : Finset (Vertex r), Feasible (splice H r) k a b S ∧ R.readout () ⟨I, V, r⟩ S ≤ B) ↔
      (∃ (e : Bool) (Q : I → Row k), Compatible a b e Q ∧
        totalCost e Q (fun i => rowCost (H i) (r i)) ≤ (B : ℕ∞)))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have rows := (budget_iff graphs.{u, v} roots 1 0 0 0 (by decide) (by decide) (by decide)).mp
    ⟨∅, feasible_empty, Nat.le_refl 0⟩
  obtain ⟨_, _, impossible⟩ := (h graphs.{u, v} roots 1 0 0 0
    (by decide) (by decide) (by decide)).mpr rows
  exact (by decide : ¬ (1 : ℕ) ≤ 0) impossible

def family : Registration arena.{u, v} (type_of% @budget_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@budget_iff, rejected, rejected_law⟩
  sensitivity := ⟨fun role => ⟨rejected, fun other h => (h (Subsingleton.elim other role)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨⟨Index.{u}, Factor.{u, v}, roots⟩, ∅, {none}, ?_⟩
    change (∅ : Finset SpliceVertex.{u, v}).card ≠ ({none} : Finset SpliceVertex.{u, v}).card
    simp

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@budget_iff.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable.budget_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable.Budget.family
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
    owner := `D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Budget

namespace Entry

private abbrev Parameters :=
  Σ (I : Type u) (V : I → Type v) (H : ∀ i, SimpleGraph (V i))
    (_r : ∀ i, V i) (_decI : DecidableEq I) (_decV : ∀ i, DecidableEq (V i))
    (_decH : ∀ i, DecidableRel (H i).Adj) (_finI : Fintype I)
    (_finV : ∀ i, Fintype (V i)) (_k : ℕ), ℕ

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
  let ⟨I, V, H, r, decI, decV, decH, finI, finV, k, a⟩ := p
  @tableEntry I V H r decI decV decH finI finV k a b

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ p b => readTable p b) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {I : Type u} {V : I → Type v} (H : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)
    [decI : DecidableEq I] [decV : ∀ i, DecidableEq (V i)] [decH : ∀ i, DecidableRel (H i).Adj]
    [finI : Fintype I] [finV : ∀ i, Fintype (V i)] (k a b : ℕ), 0 < k → a ≤ k → b ≤ k →
    adjacencyEntry (splice H r) k a b =
      R.readout () ⟨I, V, H, r, decI, decV, decH, finI, finV, k, a⟩ b

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have impossible := h graphs.{u, v} roots 1 0 0 (by decide) (by decide) (by decide)
  change adjacencyEntry (splice graphs.{u, v} roots) 1 0 0 = ⊤ at impossible
  rw [empty_entry] at impossible
  exact WithTop.zero_ne_top impossible

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  refine ⟨⟨Index.{u}, Factor.{u, v}, graphs, roots, inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, inferInstance, fun _ => inferInstance, 1, 0⟩, 0, 1, ?_⟩
  change tableEntry graphs.{u, v} roots 1 0 0 ≠ tableEntry graphs.{u, v} roots 1 0 1
  rw [← adjacencyEntry_eq_tableEntry graphs.{u, v} roots 1 0 0 (by decide) (by decide) (by decide),
    ← adjacencyEntry_eq_tableEntry graphs.{u, v} roots 1 0 1 (by decide) (by decide) (by decide),
    empty_entry]
  exact ne_of_lt (lt_of_lt_of_le (by simp) positive_entry.{u, v})

def family : Registration arena.{u, v} (type_of% @adjacencyEntry_eq_tableEntry.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adjacencyEntry_eq_tableEntry, rejected, rejected_law⟩
  sensitivity := ⟨fun role => ⟨rejected, fun other h => (h (Subsingleton.elim other role)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adjacencyEntry_eq_tableEntry.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable.adjacencyEntry_eq_tableEntry.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable.Entry.family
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
    owner := `D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable
    definition := none
    coordinates := #[0, 1, 2, 3, 9, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Entry

end

end Reg.D5.S3.Combinatorics.Graph.Distances.SpliceAdjacencyTable
