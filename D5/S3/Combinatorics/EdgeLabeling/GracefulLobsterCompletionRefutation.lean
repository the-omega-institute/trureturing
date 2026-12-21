/- GID: D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.claim; result=D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.result; claim=D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.claim
   digest: A left-layered lobster labeling of span seven has no graceful completion in the same interval. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fin.VecNotation

/-!
A six-edge counterexample to Okechukwu’s completion question
(arXiv:2611.01340v1, section 5, page 9).
The labeling uses the displayed left-layered formulas of Barrientos and Krop,
arXiv:1402.0196v3, Theorems 2.2 and 2.4.

Vertex indices name positions in level order. Labels are computed separately.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open SimpleGraph
open scoped Sym2

namespace D5.S3.Combinatorics.EdgeLabeling.GracefulLobsterCompletionRefutation

universe u

private def listedGraph {V : Type u} (edges : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (↑edges : Set (Sym2 V))

private instance {V : Type u} [DecidableEq V] (edges : Finset (Sym2 V)) :
    DecidableRel (listedGraph edges).Adj :=
  fun u v => inferInstanceAs (Decidable (s(u, v) ∈ edges ∧ u ≠ v))

def originalEdges : Finset (Sym2 (Fin 7)) :=
  {s(0,1), s(1,2), s(2,3), s(2,4), s(3,5), s(4,6)}

def witness : SimpleGraph (Fin 7) := listedGraph originalEdges

private instance witnessDecidableAdj : DecidableRel witness.Adj :=
  inferInstanceAs (DecidableRel (listedGraph originalEdges).Adj)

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

private def levelSize (j : ℕ) : ℕ := (level j).length

private def consecutive (j : ℕ) : List (Fin 7 × Fin 7) :=
  (level j).zip (level j).tail

/-- The count of parents to the right of the first non-sibling pair's left parent. -/
def excess (j : ℕ) : ℕ :=
  match (consecutive j).find? (fun pair => parent pair.1 != parent pair.2) with
  | none => 0
  | some (v, _) => ((level (j - 1)).dropWhile (· != parent v)).tail.length

private def levelWeight (j : ℕ) : ℕ := levelSize j + excess j

/-- The lower endpoint for level `4 - 2*i` in the displayed formula. -/
private def evenBase (i : ℕ) : ℕ :=
  ((List.range i).map (fun j => levelWeight (4 - 2*j))).sum

private def offsetB : ℕ := evenBase (4/2 + 1)

/-- The lower endpoint for level `5 - 2*i` in the displayed formula. -/
private def oddBase (i : ℕ) : ℕ :=
  offsetB + ((List.range (2 + 1 - i)).map (fun j => levelWeight (1 + 2*j))).sum
    - levelSize (5 - 2*i)

/-- Column indices are zero-based. Even levels descend and odd levels ascend. -/
private def bkLabelAt (j column : ℕ) : ℕ :=
  if j % 2 = 0 then evenBase ((4 - j)/2) + (levelSize j - 1 - column)
  else oddBase ((5 - j)/2) + column

private def vertexLevel : Fin 7 → ℕ := ![0,1,2,3,3,4,4]
private def vertexColumn : Fin 7 → ℕ := ![0,0,0,0,1,0,1]

def label (v : Fin 7) : ℕ := bkLabelAt (vertexLevel v) (vertexColumn v)

private theorem source_label_table :
    ∀ v : Fin 7, label v = (![4,5,3,6,7,1,0] : Fin 7 → ℕ) v := by decide

/-- The absolute difference of a label function on an undirected edge. -/
def edgeDiff {V : Type u} (labels : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun v w => Nat.dist (labels v) (labels w),
    fun v w => Nat.dist_comm (labels v) (labels w)⟩

/-- The usual definition: `m` edges, bijective vertex labels in `[0,m]`, distinct differences. -/
def Graceful {V : Type u} (G : SimpleGraph V) {m : ℕ} (labels : V → Fin (m + 1)) : Prop :=
  Nat.card G.edgeSet = m ∧ Function.Bijective labels ∧
    Set.InjOn (edgeDiff (fun v => (labels v).val)) G.edgeSet

/-- Each positive difference up to the edge count occurs, by equal cardinality. -/
private theorem graceful_covers_difference {V : Type u} {G : SimpleGraph V} {m : ℕ}
    {labels : V → Fin (m + 1)} (h : Graceful G labels) {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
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
    change diff a = diff b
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
    ∃ p : G.Walk a a, p.IsCycle := by
  let p : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  refine ⟨p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by change 3 ≤ 4; decide⟩⟩
  rw [Walk.isPath_def]
  change [b,c,d,a].Nodup
  simp [hbc.ne, hbd, hab.ne.symm, hcd.ne, hac.symm, hda.ne]

/-- Under the bound, the endpoints in increasing label order are already in the witness. -/
private theorem difference_six_endpoints {V : Type u} {G : SimpleGraph V} {labels : V → ℕ}
    {e : Fin 7 ↪ V} (hp : Preserves G labels e) (hi : Function.Injective labels)
    (hb : ∀ v, labels v ≤ 7) {x y : V}
    (hxy : labels x ≤ labels y) (hd : Nat.dist (labels x) (labels y) = 6) :
    (x = e 6 ∧ y = e 3) ∨ (x = e 5 ∧ y = e 4) := by
  have e0 : labels (e 6) = 0 := (hp.2 6).trans (source_label_table 6)
  have e1 : labels (e 5) = 1 := (hp.2 5).trans (source_label_table 5)
  have e6 : labels (e 3) = 6 := (hp.2 3).trans (source_label_table 3)
  have e7 : labels (e 4) = 7 := (hp.2 4).trans (source_label_table 4)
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
    ∃ a, ∃ p : G.Walk a a, p.IsCycle := by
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
  · obtain ⟨p, hc⟩ := cycle_of_four
      (hp.1 (show witness.Adj 6 4 by decide))
      (hp.1 (show witness.Adj 4 2 by decide))
      (hp.1 (show witness.Adj 2 3 by decide)) adj.symm
      (fun h => (by decide : (6 : Fin 7) ≠ 2) (e.injective h))
      (fun h => (by decide : (4 : Fin 7) ≠ 3) (e.injective h))
    exact ⟨e 6, p, hc⟩
  · obtain ⟨p, hc⟩ := cycle_of_four
      (hp.1 (show witness.Adj 5 3 by decide))
      (hp.1 (show witness.Adj 3 2 by decide))
      (hp.1 (show witness.Adj 2 4 by decide)) adj.symm
      (fun h => (by decide : (5 : Fin 7) ≠ 2) (e.injective h))
      (fun h => (by decide : (3 : Fin 7) ≠ 4) (e.injective h))
    exact ⟨e 5, p, hc⟩

private theorem no_difference_six_in_acyclic_host {V : Type u} {G : SimpleGraph V} {labels : V → ℕ}
    {e : Fin 7 ↪ V} (hp : Preserves G labels e) (hi : Function.Injective labels)
    (hb : ∀ v, labels v ≤ 7) (hac : G.IsAcyclic) :
    ¬ ∃ x y, G.Adj x y ∧ Nat.dist (labels x) (labels y) = 6 := by
  intro hedge
  obtain ⟨_, p, hc⟩ := difference_six_forces_cycle hp hi hb hedge
  exact hac p hc

/-- In-span graceful supertree completion of this particular source labeling. -/
def Completion (R : ℕ) : Prop :=
  ∃ (V : Type u) (G : SimpleGraph V) (m : ℕ) (labels : V → Fin (m + 1)) (e : Fin 7 ↪ V),
    G.IsTree ∧ Graceful G labels ∧ (∀ v, (labels v).val ≤ R) ∧
      Preserves G (fun v => (labels v).val) e

private theorem completion_obstruction {V : Type u} {G : SimpleGraph V} {m : ℕ}
    {labels : V → Fin (m + 1)} {e : Fin 7 ↪ V}
    (ht : G.IsTree) (hg : Graceful G labels) (hb : ∀ v, (labels v).val ≤ 7)
    (hp : Preserves G (fun v => (labels v).val) e) : False := by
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
theorem result : ¬ claim := by
  rintro ⟨V, G, m, labels, e, ht, hg, hb, hp⟩
  exact completion_obstruction ht hg hb hp

end D5.S3.Combinatorics.EdgeLabeling.GracefulLobsterCompletionRefutation
