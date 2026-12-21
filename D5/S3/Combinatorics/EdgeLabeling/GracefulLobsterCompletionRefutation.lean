/- GID: D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation
   mirror-E: none(waiver:utility-refutation-no-experimental-artifact)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.claim; result=D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.result; claim=D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.claim
   digest: The published seven-vertex left-layered lobster labeling has no graceful same-span completion, and its explicit completion first occurs at span eight. -/

import D5.S3.Combinatorics.Graph.Distances.TreeTransmission
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
A six-edge counterexample to the completion question of Okechukwu, arXiv:2611.01340v1, section 5, page 9.
The labeling uses the displayed left-layered formulas of Barrientos and Krop,
arXiv:1402.0196v3, Theorems 2.2 and 2.4.

Vertex indices name positions in level order. Labels are computed separately.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open SimpleGraph
open D5.S3.Combinatorics.Graph.Distances.Transmission (path_length_eq_dist)
open scoped Sym2

namespace D5.S3.Combinatorics.EdgeLabeling.GracefulLobsterCompletionRefutation

universe u

private def listedGraph {V : Type u} (edges : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (↑edges : Set (Sym2 V))

private instance {V : Type u} [DecidableEq V] (edges : Finset (Sym2 V)) :
    DecidableRel (listedGraph edges).Adj :=
  fun u v => inferInstanceAs (Decidable (s(u, v) ∈ edges ∧ u ≠ v))

private theorem listed_edgeSet {V : Type u} (edges : Finset (Sym2 V))
    (noLoops : ∀ e ∈ edges, ¬ e.IsDiag) :
    (listedGraph edges).edgeSet = (↑edges : Set (Sym2 V)) := by
  rw [listedGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  exact ⟨And.left, fun he => ⟨he, noLoops e he⟩⟩

private theorem listed_edge_count {V : Type u} (edges : Finset (Sym2 V))
    (noLoops : ∀ e ∈ edges, ¬ e.IsDiag) :
    Nat.card (listedGraph edges).edgeSet = edges.card := by
  rw [listed_edgeSet edges noLoops]
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

def originalEdges : Finset (Sym2 (Fin 7)) :=
  {s(0,1), s(1,2), s(2,3), s(2,4), s(3,5), s(4,6)}

def witness : SimpleGraph (Fin 7) := listedGraph originalEdges

instance witnessDecidableAdj : DecidableRel witness.Adj := inferInstanceAs (DecidableRel (listedGraph originalEdges).Adj)

private theorem original_no_loops : ∀ e ∈ originalEdges, ¬ e.IsDiag := by decide

private theorem witness_edge_count : Nat.card witness.edgeSet = 6 :=
  (listed_edge_count originalEdges original_no_loops).trans (by decide)

/-- The left-to-right vertex indices at each level. -/
def level : ℕ → List (Fin 7)
  | 0 => [0]
  | 1 => [1]
  | 2 => [2]
  | 3 => [3,4]
  | 4 => [5,6]
  | _ + 5 => []

/-- The root has no parent. Its entry is unused in the excess computation. -/
def parent : Fin 7 → Fin 7 := ![0,0,1,2,2,3,4]

def levelSize (j : ℕ) : ℕ := (level j).length

def consecutive (j : ℕ) : List (Fin 7 × Fin 7) :=
  (level j).zip (level j).tail

/-- The count of parents to the right of the first non-sibling pair's left parent. -/
def excess (j : ℕ) : ℕ :=
  match (consecutive j).find? (fun pair => parent pair.1 != parent pair.2) with
  | none => 0
  | some (v, _) => ((level (j - 1)).dropWhile (· != parent v)).tail.length

private def levelWeight (j : ℕ) : ℕ := levelSize j + excess j

/-- The lower endpoint for level `4 - 2*i` in the displayed formula. -/
def evenBase (i : ℕ) : ℕ :=
  ((List.range i).map (fun j => levelWeight (4 - 2*j))).sum

def offsetB : ℕ := evenBase (4/2 + 1)

/-- The lower endpoint for level `5 - 2*i` in the displayed formula. -/
def oddBase (i : ℕ) : ℕ :=
  offsetB + ((List.range (2 + 1 - i)).map (fun j => levelWeight (1 + 2*j))).sum
    - levelSize (5 - 2*i)

/-- Column indices are zero-based. Even levels descend and odd levels ascend. -/
def bkLabelAt (j column : ℕ) : ℕ :=
  if j % 2 = 0 then evenBase ((4 - j)/2) + (levelSize j - 1 - column)
  else oddBase ((5 - j)/2) + column

def labelTable : List (List ℕ) :=
  (List.range 5).map fun j => (List.range (levelSize j)).map (bkLabelAt j)

def vertexLevel : Fin 7 → ℕ := ![0,1,2,3,3,4,4]
def vertexColumn : Fin 7 → ℕ := ![0,0,0,0,1,0,1]

def label (v : Fin 7) : ℕ := bkLabelAt (vertexLevel v) (vertexColumn v)

private theorem source_label_table :
    (List.range 5).map levelSize = [1,1,1,2,2] ∧
    (List.range 5).map excess = [0,0,0,0,1] ∧
    offsetB = 5 ∧
    labelTable = [[4],[5],[3],[6,7],[1,0]] ∧
    (List.range 5).map (fun j => (level j).map label) = labelTable ∧
    (∀ v : Fin 7, label v = (![4,5,3,6,7,1,0] : Fin 7 → ℕ) v) := by decide

/-- The absolute difference of a label function on an undirected edge. -/
def edgeDiff {V : Type u} (labels : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun v w => Nat.dist (labels v) (labels w), fun v w => Nat.dist_comm (labels v) (labels w)⟩

@[simp] private theorem edgeDiff_pair {V : Type u} (labels : V → ℕ) (v w : V) :
    edgeDiff labels s(v,w) = Nat.dist (labels v) (labels w) := rfl

/-- The usual definition: `m` edges, bijective vertex labels in `[0,m]`, distinct differences. -/
def Graceful {V : Type u} (G : SimpleGraph V) {m : ℕ} (labels : V → Fin (m+1)) : Prop :=
  Nat.card G.edgeSet = m ∧ Function.Bijective labels ∧
    Set.InjOn (edgeDiff (fun v => (labels v).val)) G.edgeSet

/-- Each positive difference up to the edge count occurs, by equal cardinality. -/
private theorem graceful_covers_difference {V : Type u} {G : SimpleGraph V} {m : ℕ}
    {labels : V → Fin (m+1)} (h : Graceful G labels) {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    ∃ x y, G.Adj x y ∧ Nat.dist (labels x).val (labels y).val = k := by
  classical
  let : Finite V := Finite.of_injective labels h.2.1.1
  let : Fintype G.edgeSet := Fintype.ofFinite _
  let diff := edgeDiff (fun v => (labels v).val)
  have bounds (e : G.edgeSet) : 0 < diff e ∧ diff e ≤ m := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.inductionOn with
    | _ x y =>
      have adj : G.Adj x y := he
      have ne : (labels x).val ≠ (labels y).val :=
        fun hv => adj.ne (h.2.1.1 (Fin.ext hv))
      have hx := (labels x).isLt
      have hy := (labels y).isLt
      change 0 < Nat.dist (labels x).val (labels y).val ∧
        Nat.dist (labels x).val (labels y).val ≤ m
      unfold Nat.dist
      omega
  let f (e : G.edgeSet) : Fin m := ⟨diff e - 1, by have := (bounds e).2; omega⟩
  have injective : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply h.2.2 a.prop b.prop
    have eq := congrArg Fin.val hab
    change diff a - 1 = diff b - 1 at eq
    have ha := (bounds a).1
    have hb := (bounds b).1
    show diff a = diff b
    omega
  have surjective : Function.Surjective f := by
    by_contra hs
    have lt := Fintype.card_lt_of_injective_not_surjective f injective hs
    rw [← Nat.card_eq_fintype_card, h.1, Fintype.card_fin] at lt
    exact (lt_irrefl m) lt
  obtain ⟨⟨e, he⟩, heq⟩ := surjective ⟨k-1, by omega⟩
  have eq : diff e - 1 = k - 1 := congrArg Fin.val heq
  have pos : 0 < diff e := (bounds ⟨e, he⟩).1
  have key : diff e = k := by omega
  induction e using Sym2.inductionOn with
  | _ x y => exact ⟨x, y, he, key⟩

def Preserves {V : Type u} (G : SimpleGraph V) (labels : V → ℕ) (e : Fin 7 ↪ V) : Prop :=
  (∀ ⦃x y⦄, witness.Adj x y → G.Adj (e x) (e y)) ∧
    ∀ x, labels (e x) = label x

private theorem cycle_of_four {V : Type u} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ p : G.Walk a a, p.IsCycle ∧ p.support = [a,b,c,d,a] := by
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  refine ⟨p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by change 3 ≤ 4; decide⟩, rfl⟩
  rw [Walk.isPath_def]
  change [b,c,d,a].Nodup
  simp [hbc.ne, hbd, hab.ne.symm, hcd.ne, hac.symm, hda.ne]

/-- Under the bound, the endpoints in increasing label order are already in the witness. -/
private theorem difference_six_endpoints {V : Type u} {G : SimpleGraph V} {labels : V → ℕ}
    {e : Fin 7 ↪ V} (hp : Preserves G labels e) (hi : Function.Injective labels)
    (hb : ∀ v, labels v ≤ 7) {x y : V}
    (hxy : labels x ≤ labels y) (hd : Nat.dist (labels x) (labels y) = 6) :
    (x = e 6 ∧ y = e 3) ∨ (x = e 5 ∧ y = e 4) := by
  have e0 : labels (e 6) = 0 := (hp.2 6).trans (source_label_table.2.2.2.2.2 6)
  have e1 : labels (e 5) = 1 := (hp.2 5).trans (source_label_table.2.2.2.2.2 5)
  have e6 : labels (e 3) = 6 := (hp.2 3).trans (source_label_table.2.2.2.2.2 3)
  have e7 : labels (e 4) = 7 := (hp.2 4).trans (source_label_table.2.2.2.2.2 4)
  unfold Nat.dist at hd
  have hcases :
      (labels x = 0 ∧ labels y = 6) ∨ (labels x = 1 ∧ labels y = 7) := by
    have := hb y
    omega
  rcases hcases with h | h
  · exact Or.inl ⟨hi (h.1.trans e0.symm), hi (h.2.trans e6.symm)⟩
  · exact Or.inr ⟨hi (h.1.trans e1.symm), hi (h.2.trans e7.symm)⟩

/-- A difference-six edge yields the prescribed four-cycle in either endpoint case. -/
private theorem difference_six_forces_cycle {V : Type u} {G : SimpleGraph V} {labels : V → ℕ}
    {e : Fin 7 ↪ V} (hp : Preserves G labels e) (hi : Function.Injective labels)
    (hb : ∀ v, labels v ≤ 7)
    (hedge : ∃ x y, G.Adj x y ∧ Nat.dist (labels x) (labels y) = 6) :
    (∃ p : G.Walk (e 6) (e 6), p.IsCycle ∧ p.support.map labels = [0,7,3,6,0]) ∨
    (∃ p : G.Walk (e 5) (e 5), p.IsCycle ∧ p.support.map labels = [1,6,3,7,1]) := by
  obtain ⟨x, y, adj, diff⟩ := hedge
  have ordered : G.Adj (e 6) (e 3) ∨ G.Adj (e 5) (e 4) := by
    by_cases h : labels x ≤ labels y
    · rcases difference_six_endpoints hp hi hb h diff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl adj
      · exact Or.inr adj
    · rcases difference_six_endpoints hp hi hb (Nat.le_of_not_ge h)
          ((Nat.dist_comm _ _).trans diff) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl adj.symm
      · exact Or.inr adj.symm
  rcases ordered with adj | adj
  · obtain ⟨p, hc, hs⟩ := cycle_of_four
      (hp.1 (show witness.Adj 6 4 by decide))
      (hp.1 (show witness.Adj 4 2 by decide))
      (hp.1 (show witness.Adj 2 3 by decide)) adj.symm
      (fun h => (by decide : (6 : Fin 7) ≠ 2) (e.injective h))
      (fun h => (by decide : (4 : Fin 7) ≠ 3) (e.injective h))
    exact Or.inl ⟨p, hc, by rw [hs]; simp only [List.map_cons, List.map_nil, hp.2]; rfl⟩
  · obtain ⟨p, hc, hs⟩ := cycle_of_four
      (hp.1 (show witness.Adj 5 3 by decide))
      (hp.1 (show witness.Adj 3 2 by decide))
      (hp.1 (show witness.Adj 2 4 by decide)) adj.symm
      (fun h => (by decide : (5 : Fin 7) ≠ 2) (e.injective h))
      (fun h => (by decide : (3 : Fin 7) ≠ 4) (e.injective h))
    exact Or.inr ⟨p, hc, by rw [hs]; simp only [List.map_cons, List.map_nil, hp.2]; rfl⟩

private theorem no_difference_six_in_acyclic_host {V : Type u} {G : SimpleGraph V} {labels : V → ℕ}
    {e : Fin 7 ↪ V} (hp : Preserves G labels e) (hi : Function.Injective labels)
    (hb : ∀ v, labels v ≤ 7) (hac : G.IsAcyclic) :
    ¬ ∃ x y, G.Adj x y ∧ Nat.dist (labels x) (labels y) = 6 := by
  intro hedge
  rcases difference_six_forces_cycle hp hi hb hedge with ⟨p, hc, _⟩ | ⟨p, hc, _⟩
  · exact hac p hc
  · exact hac p hc

/-- In-span graceful supertree completion of this particular source labeling. -/
def Completion (R : ℕ) : Prop :=
  ∃ (V : Type u) (G : SimpleGraph V) (m : ℕ) (labels : V → Fin (m+1)) (e : Fin 7 ↪ V),
    G.IsTree ∧ Graceful G labels ∧ (∀ v, (labels v).val ≤ R) ∧
      Preserves G (fun v => (labels v).val) e

private theorem no_same_span_completion : ¬ Completion.{u} 7 := by
  rintro ⟨V, G, m, labels, e, ht, hg, hb, hp⟩
  have card_le := Fintype.card_le_of_injective (labels ∘ e) (hg.2.1.1.comp e.injective)
  simp only [Fintype.card_fin] at card_le
  exact no_difference_six_in_acyclic_host hp
    (fun _ _ h => hg.2.1.1 (Fin.ext h))
    hb ht.isAcyclic
    (graceful_covers_difference hg (by decide : 0 < 6) (by omega))

/-- A graceful host has a bijection to `Fin (m + 1)`, so every finite
labeled host has an isomorphic representative at universe zero. -/
def claim : Prop := Completion.{0} 7

/-- A graceful supertree preserving these labels cannot fit inside `[0, 7]`. -/
theorem result : ¬ claim := no_same_span_completion

/-- Each original arm consists of its midpoint followed by its outer leaf. -/
def arm : Fin 3 → Fin 7 × Fin 7 := ![(1,0),(3,5),(4,6)]

private theorem subdivided_three_edge_star :
    (∀ x y, witness.Adj x y ↔
      ∃ i : Fin 3,
        (x = 2 ∧ y = (arm i).1) ∨ (y = 2 ∧ x = (arm i).1) ∨
        (x = (arm i).1 ∧ y = (arm i).2) ∨ (y = (arm i).1 ∧ x = (arm i).2)) ∧
    (∀ i : Fin 3, (arm i).1 ≠ (2 : Fin 7) ∧ (arm i).2 ≠ (2 : Fin 7)) ∧
    Function.Injective (fun i => (arm i).1) ∧ Function.Injective (fun i => (arm i).2) ∧
    (∀ i j : Fin 3, (arm i).1 ≠ (arm j).2) ∧
    ∀ v : Fin 7, v = 2 ∨ ∃ i : Fin 3, v = (arm i).1 ∨ v = (arm i).2 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide⟩
  · change ∀ i j : Fin 3, (arm i).1 = (arm j).1 → i = j
    decide
  · change ∀ i j : Fin 3, (arm i).2 = (arm j).2 → i = j
    decide

private def hubWalk (v : Fin 7) : witness.Walk 2 v :=
  if h : v = 0 then h ▸ .cons (show witness.Adj 2 1 by decide) (.cons (by decide) .nil)
  else if h : v = 1 then h ▸ .cons (by decide) .nil
  else if h : v = 2 then h ▸ .nil
  else if h : v = 3 then h ▸ .cons (by decide) .nil
  else if h : v = 4 then h ▸ .cons (by decide) .nil
  else if h : v = 5 then h ▸ .cons (show witness.Adj 2 3 by decide) (.cons (by decide) .nil)
  else have h : v = 6 := by omega
       h ▸ .cons (show witness.Adj 2 4 by decide) (.cons (by decide) .nil)

private theorem witness_is_tree : witness.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  exact ⟨connected_iff_exists_forall_reachable.mpr ⟨2, fun v => ⟨hubWalk v⟩⟩, by rw [witness_edge_count, Nat.card_eq_fintype_card, Fintype.card_fin]⟩

private def rootToHub : witness.Walk 0 2 :=
  .cons (show witness.Adj 0 1 by decide) (.cons (by decide) .nil)

private def rootWalk (v : Fin 7) : witness.Walk 0 v :=
  if h : v = 0 then h ▸ .nil
  else if h : v = 1 then h ▸ .cons (by decide) .nil
  else rootToHub.append (hubWalk v)

private theorem rootWalk_spec (v : Fin 7) :
    (rootWalk v).IsPath ∧ (rootWalk v).length = vertexLevel v := by
  rw [Walk.isPath_def]
  fin_cases v <;> decide

private theorem root_distance (v : Fin 7) : witness.dist 0 v = vertexLevel v :=
  (path_length_eq_dist witness_is_tree _ (rootWalk_spec v).1).symm.trans (rootWalk_spec v).2

private theorem level_distances (j : Fin 5) (v : Fin 7) :
    v ∈ level j.val ↔ witness.dist 0 v = j.val := by
  rw [root_distance]
  revert j v
  decide

private theorem hub_dist_le_two (v : Fin 7) : witness.dist 2 v ≤ 2 := by
  refine (witness.dist_le (hubWalk v)).trans ?_
  fin_cases v <;> decide

private theorem witness_diameter : witness.diam = 4 := by
  have htop := connected_iff_ediam_ne_top.mp witness_is_tree.connected
  have upper (u v : Fin 7) : witness.dist u v ≤ 4 := by
    have ht := witness_is_tree.connected.dist_triangle (u := u) (v := 2) (w := v)
    rw [witness.dist_comm (u := u) (v := 2)] at ht
    have hu := hub_dist_le_two u
    have hv := hub_dist_le_two v
    omega
  obtain ⟨u, v, hd⟩ := witness.exists_dist_eq_diam
  have hle : witness.diam ≤ 4 := hd ▸ upper u v
  have hge := witness.dist_le_diam htop (u := 0) (v := 6)
  rw [root_distance] at hge
  exact Nat.le_antisymm hle hge

private theorem root_is_diameter_end :
    (∀ v : Fin 7, witness.Adj 0 v ↔ v = 1) ∧ witness.dist 0 6 = witness.diam := by
  exact ⟨by decide, by rw [root_distance, witness_diameter]; decide⟩

/-- The rightmost rooted path is a diameter path and is within distance two of every vertex. -/
private theorem witness_is_lobster :
    witness.IsTree ∧
    ∃ p : witness.Walk 0 6, p.IsPath ∧ p.length = witness.diam ∧
      p.support = [0,1,2,4,6] ∧
      ∀ v : Fin 7, ∃ w ∈ p.support, witness.dist v w ≤ 2 := by
  refine ⟨witness_is_tree, rootWalk 6, (rootWalk_spec 6).1, ?_, by decide, ?_⟩
  · rw [(rootWalk_spec 6).2, witness_diameter]
    decide
  · intro v
    exact ⟨2, by decide, by rw [witness.dist_comm (u := v) (v := 2)]; exact hub_dist_le_two v⟩

private def otherBranchPath : witness.Walk 5 6 :=
  .cons (show witness.Adj 5 3 by decide) (.cons (show witness.Adj 3 2 by decide)
    (.cons (show witness.Adj 2 4 by decide) (.cons (by decide) .nil)))

private def siblingPath : witness.Walk 3 4 :=
  .cons (show witness.Adj 3 2 by decide) (.cons (by decide) .nil)

private theorem left_layer_excess_test (j : Fin 5) (u v : Fin 7)
    (h : (u,v) ∈ consecutive j.val) :
    2 < witness.dist u v ↔ parent u ≠ parent v := by
  have same : witness.dist 3 4 = 2 :=
    (path_length_eq_dist witness_is_tree siblingPath (by rw [Walk.isPath_def]; decide)).symm
  have separate : witness.dist 5 6 = 4 :=
    (path_length_eq_dist witness_is_tree otherBranchPath (by rw [Walk.isPath_def]; decide)).symm
  have pairs :
      ∀ (j : Fin 5) (u v : Fin 7), (u,v) ∈ consecutive j.val →
        (u = 3 ∧ v = 4) ∨ (u = 5 ∧ v = 6) := by decide
  rcases pairs j u v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [same]
    decide
  · rw [separate]
    decide

/-- Only the two midpoint siblings have a nontrivial sibling order.
Their degrees and descendant heights tie, and the two leaves follow that order. -/
private theorem left_layer_parent_order :
    (∀ v : Fin 7, v ≠ 0 →
      witness.Adj (parent v) v ∧ vertexLevel (parent v) + 1 = vertexLevel v) ∧
    witness.degree 3 = 2 ∧ witness.degree 4 = 2 ∧
    (∀ v : Fin 7, witness.Adj 3 v ↔ v = 2 ∨ v = 5) ∧
    (∀ v : Fin 7, witness.Adj 4 v ↔ v = 2 ∨ v = 6) ∧
    parent 5 = 3 ∧ parent 6 = 4 ∧ level 3 = [3,4] ∧ level 4 = [5,6] := by
  decide

private def descendant (v w : Fin 7) : Prop :=
  vertexLevel v < vertexLevel w ∧ (parent^[vertexLevel w - vertexLevel v]) w = v

private instance (v w : Fin 7) : Decidable (descendant v w) :=
  inferInstanceAs (Decidable (_ ∧ _ = v))

private def descendantHeight (v : Fin 7) : ℕ :=
  Finset.univ.sup fun w : Fin 7 =>
    if descendant v w then vertexLevel w - vertexLevel v else 0

private def leftOf (v w : Fin 7) : Prop :=
  vertexLevel v = vertexLevel w ∧ vertexColumn v < vertexColumn w

private instance (v w : Fin 7) : Decidable (leftOf v w) :=
  inferInstanceAs (Decidable (_ = vertexLevel w ∧ _ < vertexColumn w))

/-- The layer positions obey the sibling sort and inherit the order of distinct branches. -/
private theorem left_layer_order_rules :
    (∀ v : Fin 7, (level (vertexLevel v))[vertexColumn v]? = some v) ∧
    (∀ v : Fin 7, descendantHeight v = (![4,3,2,1,1,0,0] : Fin 7 → ℕ) v) ∧
    (∀ v w : Fin 7, leftOf v w → parent v = parent w →
      descendantHeight v ≤ descendantHeight w ∧
      (descendantHeight v = descendantHeight w → witness.degree w ≤ witness.degree v)) ∧
    (∀ v w a b : Fin 7, leftOf v w → descendant v a → descendant w b →
      vertexLevel a = vertexLevel b → leftOf a b) := by
  decide

private theorem witness_label_reaches_lobster_bound :
    (3 * Nat.card witness.edgeSet - witness.diam) / 2 = 7 ∧
    (∀ v, label v ≤ 7) ∧ label 4 = 7 := by
  rw [witness_edge_count, witness_diameter]
  decide

private theorem listed_distinct_differences {V : Type u} (edges : Finset (Sym2 V))
    (labels : V → ℕ) (noLoops : ∀ e ∈ edges, ¬ e.IsDiag)
    (distinct : ∀ a b : edges, edgeDiff labels a = edgeDiff labels b → a = b) :
    Set.InjOn (edgeDiff labels) (listedGraph edges).edgeSet := by
  rw [listed_edgeSet edges noLoops]
  intro a ha b hb eq
  exact congrArg Subtype.val (distinct ⟨a, ha⟩ ⟨b, hb⟩ eq)

private theorem witness_range_relaxed :
    Function.Injective label ∧ (∀ v, label v ≤ 7) ∧
    Set.InjOn (edgeDiff label) witness.edgeSet := by
  refine ⟨?_, by decide, listed_distinct_differences originalEdges label original_no_loops ?_⟩
  · change ∀ x y : Fin 7, label x = label y → x = y
    decide
  · decide

def inclusion : Fin 7 ↪ Fin 9 := Fin.castAddEmb 2

/-- Vertices 7 and 8 are new, with labels 8 and 2. Vertex 6 already has label 0. -/
def completionLabels : Fin 9 → Fin 9 := ![4,5,3,6,7,1,0,8,2]

def completionEdges : Finset (Sym2 (Fin 9)) :=
  {s(0,1), s(1,2), s(2,3), s(2,4), s(3,5), s(4,6), s(6,7), s(7,8)}

def completionGraph : SimpleGraph (Fin 9) := listedGraph completionEdges

private instance completionDecidableAdj : DecidableRel completionGraph.Adj :=
  inferInstanceAs (DecidableRel (listedGraph completionEdges).Adj)

private theorem completion_adds_path :
    completionEdges = originalEdges.image (Sym2.map inclusion) ∪ {s(6,7),s(7,8)} ∧
    (([6,7,8] : List (Fin 9)).map fun v => (completionLabels v).val) = [0,8,2] ∧
    edgeDiff (fun v => (completionLabels v).val) s(6,7) = 8 ∧
    edgeDiff (fun v => (completionLabels v).val) s(7,8) = 6 := by
  decide

private theorem completion_no_loops : ∀ e ∈ completionEdges, ¬ e.IsDiag := by decide

private theorem completion_preserves :
    Preserves completionGraph (fun v => (completionLabels v).val) inclusion := by
  change (∀ x y : Fin 7, witness.Adj x y → completionGraph.Adj (inclusion x) (inclusion y)) ∧
    ∀ x : Fin 7, (completionLabels (inclusion x)).val = label x
  decide

private theorem completion_is_tree : completionGraph.IsTree := by
  apply isTree_iff_connected_and_card.mpr
  let hmap : witness →g completionGraph := ⟨inclusion, fun {_ _} hab => completion_preserves.1 hab⟩
  have walks : ∀ v : Fin 9, completionGraph.Walk 2 v := by
    intro v
    by_cases hv : v.val < 7
    · let w : Fin 7 := ⟨v.val, hv⟩
      have eq : inclusion w = v := Fin.ext rfl
      exact eq ▸ (hubWalk w).map hmap
    · let toSix : completionGraph.Walk 2 6 := (hubWalk (6 : Fin 7)).map hmap
      let toSeven := toSix.concat (show completionGraph.Adj 6 7 by decide)
      by_cases h7 : v = 7
      · exact h7 ▸ toSeven
      · have h8 : v = 8 := by omega
        exact h8 ▸ toSeven.concat (show completionGraph.Adj 7 8 by decide)
  refine ⟨connected_iff_exists_forall_reachable.mpr ⟨2, fun v => ⟨walks v⟩⟩, ?_⟩
  rw [completionGraph, listed_edge_count completionEdges completion_no_loops,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

private theorem completion_is_graceful : Graceful completionGraph completionLabels := by
  refine ⟨(listed_edge_count completionEdges completion_no_loops).trans (by decide),
    ⟨?_, ?_⟩, listed_distinct_differences completionEdges _ completion_no_loops ?_⟩
  · change ∀ x y : Fin 9, completionLabels x = completionLabels y → x = y
    decide
  · change ∀ y : Fin 9, ∃ x : Fin 9, completionLabels x = y
    decide
  · decide

private theorem attained_at_eight : Completion.{u} 8 := by
  let e := Equiv.ulift.{u,0} (α := Fin 9)
  let G := completionGraph.comap (e : ULift.{u} (Fin 9) → Fin 9)
  let f : ULift.{u} (Fin 9) → Fin 9 := completionLabels ∘ e
  let iso : G ≃g completionGraph := ⟨e, fun {_ _} => Iff.rfl⟩
  refine ⟨ULift.{u} (Fin 9), G, 8, f, inclusion.trans e.symm.toEmbedding, ?_, ?_, ?_, ?_⟩
  · exact iso.isTree_iff.mpr completion_is_tree
  · refine ⟨?_, completion_is_graceful.2.1.comp e.bijective, ?_⟩
    · exact (Nat.card_congr iso.mapEdgeSet).trans completion_is_graceful.1
    · intro a ha b hb eq
      induction a using Sym2.inductionOn with
      | _ a₁ a₂ =>
        induction b using Sym2.inductionOn with
        | _ b₁ b₂ =>
          have mapped : s(e a₁, e a₂) = s(e b₁, e b₂) := completion_is_graceful.2.2 ha hb eq
          exact Sym2.map.injective e.injective mapped
  · intro v
    exact Nat.le_of_lt_succ (f v).isLt
  · constructor
    · intro a b hab
      change completionGraph.Adj (e (e.symm (inclusion a))) (e (e.symm (inclusion b)))
      simpa using completion_preserves.1 hab
    · intro a
      change (completionLabels (e (e.symm (inclusion a)))).val = label a
      simpa using completion_preserves.2 a

private theorem no_completion_below_eight {R : ℕ} (hR : R < 8) : ¬ Completion.{u} R := by
  rintro ⟨V, G, m, labels, e, ht, hg, hb, hp⟩
  exact no_same_span_completion ⟨V, G, m, labels, e, ht, hg,
    fun v => (hb v).trans (by omega), hp⟩

/-- The given Barrientos–Krop labeling first admits a graceful supertree at span eight. -/
theorem minimum_span : IsLeast (Completion.{0} : Set ℕ) 8 := by
  refine ⟨attained_at_eight, ?_⟩
  intro R hR
  exact Nat.le_of_not_gt fun h => no_completion_below_eight h hR

end D5.S3.Combinatorics.EdgeLabeling.GracefulLobsterCompletionRefutation
