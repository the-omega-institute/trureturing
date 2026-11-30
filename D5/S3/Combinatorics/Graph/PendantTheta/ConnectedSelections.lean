/- GID: D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Connected dominating selections in the pendant theta graph are exactly the terminal selections with a crossed path. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.PendantTheta

open Finset

/-! The four vertices on the left are, in order, the two terminals and their
private leaves.  A path vertex is indexed by `Fin n` and a Boolean side. -/

abbrev Vertex (n : ℕ) := Fin 4 ⊕ (Fin n × Bool)

def terminalS {n : ℕ} : Vertex n := .inl 0
def terminalT {n : ℕ} : Vertex n := .inl 1
def leafS {n : ℕ} : Vertex n := .inl 2
def leafT {n : ℕ} : Vertex n := .inl 3
def pathVertex {n : ℕ} (i : Fin n) (side : Bool) : Vertex n := .inr (i, side)

private inductive ThetaEdge {n : ℕ} : Vertex n → Vertex n → Prop
  | s_leaf : ThetaEdge terminalS leafS
  | t_leaf : ThetaEdge terminalT leafT
  | s_left (i : Fin n) : ThetaEdge terminalS (pathVertex i false)
  | left_right (i : Fin n) : ThetaEdge (pathVertex i false) (pathVertex i true)
  | right_t (i : Fin n) : ThetaEdge (pathVertex i true) terminalT

def thetaGraph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj u v := ThetaEdge u v ∨ ThetaEdge v u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by rintro v (h | h) <;> cases h⟩

private theorem adj_s_leaf {n : ℕ} :
    (thetaGraph n).Adj terminalS leafS := Or.inl ThetaEdge.s_leaf

private theorem adj_t_leaf {n : ℕ} :
    (thetaGraph n).Adj terminalT leafT := Or.inl ThetaEdge.t_leaf

private theorem adj_s_left {n : ℕ} (i : Fin n) :
    (thetaGraph n).Adj terminalS (pathVertex i false) := Or.inl (ThetaEdge.s_left i)

private theorem adj_left_right {n : ℕ} (i : Fin n) :
    (thetaGraph n).Adj (pathVertex i false) (pathVertex i true) :=
  Or.inl (ThetaEdge.left_right i)

private theorem adj_right_t {n : ℕ} (i : Fin n) :
    (thetaGraph n).Adj (pathVertex i true) terminalT := Or.inl (ThetaEdge.right_t i)

private def cutSide {n : ℕ} : Vertex n → Bool
  | .inl j => decide (j = 1 ∨ j = 3)
  | .inr (_, b) => b

/-- Closed-neighborhood domination by a finite selection. -/
def IsDominatingSet {n : ℕ} (S : Finset (Vertex n)) : Prop :=
  ∀ v, v ∈ S ∨ ∃ w ∈ S, (thetaGraph n).Adj v w

/-- A dominating selection whose induced graph is connected. -/
def IsConnectedDominatingSet {n : ℕ} (S : Finset (Vertex n)) : Prop :=
  ((thetaGraph n).induce (↑S : Set (Vertex n))).Connected ∧ IsDominatingSet S

private theorem induced_reachable_of_adj {n : ℕ} {S : Finset (Vertex n)} {u v : Vertex n}
    (hu : u ∈ S) (hv : v ∈ S) (h : (thetaGraph n).Adj u v) :
    ((thetaGraph n).induce (↑S : Set (Vertex n))).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable h

private theorem reachable_label {V A : Type*} {G : SimpleGraph V}
    (f : V → A) (hedge : ∀ ⦃u v⦄, G.Adj u v → f u = f v)
    {u v : V} (h : G.Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hedge hadj).trans ih

private theorem edge_cut_eq_of_no_cross {n : ℕ} {S : Finset (Vertex n)}
    (hcross : ∀ i : Fin n, ¬ (pathVertex i false ∈ S ∧ pathVertex i true ∈ S))
    {u v : Vertex n} (hu : u ∈ S) (hv : v ∈ S)
    (h : ThetaEdge u v) : cutSide u = cutSide v := by
  cases h with
  | s_leaf => rfl
  | t_leaf => rfl
  | s_left i => rfl
  | left_right i => exact (hcross i ⟨hu, hv⟩).elim
  | right_t i => rfl

private theorem leafS_neighbor {n : ℕ} {v : Vertex n}
    (h : (thetaGraph n).Adj leafS v) : v = terminalS := by
  rcases h with h | h <;> cases h
  rfl

private theorem leafT_neighbor {n : ℕ} {v : Vertex n}
    (h : (thetaGraph n).Adj leafT v) : v = terminalT := by
  rcases h with h | h <;> cases h
  rfl

private theorem terminal_mem_of_leaf {n : ℕ} {S : Finset (Vertex n)} {leaf terminal v : Vertex n}
    (h : IsConnectedDominatingSet S) (hv : v ∈ S) (hne : leaf ≠ v)
    (hneighbor : ∀ {w}, (thetaGraph n).Adj leaf w → w = terminal) : terminal ∈ S := by
  rcases h.2 leaf with hl | ⟨w, hw, hadj⟩
  · have hreach := h.1 ⟨leaf, hl⟩ ⟨v, hv⟩
    have hd : (⟨leaf, hl⟩ : (↑S : Set (Vertex n))) ≠ ⟨v, hv⟩ :=
      fun heq => hne (congrArg Subtype.val heq)
    obtain ⟨w, hw⟩ := hreach.nonempty_neighborSet_left hd
    exact hneighbor hw ▸ w.property
  · exact hneighbor hadj ▸ hw

private theorem terminals_mem {n : ℕ} {S : Finset (Vertex n)}
    (h : IsConnectedDominatingSet S) : terminalS ∈ S ∧ terminalT ∈ S := by
  have hs : terminalS ∈ S ∨ leafS ∈ S := by
    rcases h.2 leafS with hl | ⟨w, hw, hadj⟩
    · exact Or.inr hl
    · exact Or.inl (leafS_neighbor hadj ▸ hw)
  have ht : terminalT ∈ S ∨ leafT ∈ S := by
    rcases h.2 leafT with hl | ⟨w, hw, hadj⟩
    · exact Or.inr hl
    · exact Or.inl (leafT_neighbor hadj ▸ hw)
  constructor
  · rcases ht with ht | ht
    · exact terminal_mem_of_leaf h ht (by simp [leafS, terminalT]) leafS_neighbor
    · exact terminal_mem_of_leaf h ht (by simp [leafS, leafT]) leafS_neighbor
  · rcases hs with hs | hs
    · exact terminal_mem_of_leaf h hs (by simp [leafT, terminalS]) leafT_neighbor
    · exact terminal_mem_of_leaf h hs (by simp [leafT, leafS]) leafT_neighbor

private theorem connected_of_terminals_and_cross {n : ℕ} {S : Finset (Vertex n)}
    (hs : terminalS ∈ S) (ht : terminalT ∈ S)
    (hcross : ∃ i : Fin n, pathVertex i false ∈ S ∧ pathVertex i true ∈ S) :
    ((thetaGraph n).induce (↑S : Set (Vertex n))).Connected := by
  obtain ⟨i, hil, hir⟩ := hcross
  let G := (thetaGraph n).induce (↑S : Set (Vertex n))
  have hst : G.Reachable ⟨terminalS, hs⟩ ⟨terminalT, ht⟩ := by
    apply (induced_reachable_of_adj hs hil (adj_s_left i)).trans
    apply (induced_reachable_of_adj hil hir (adj_left_right i)).trans
    exact induced_reachable_of_adj hir ht (adj_right_t i)
  have hall : ∀ v : (↑S : Set (Vertex n)), G.Reachable ⟨terminalS, hs⟩ v := by
    intro v
    rcases v with ⟨k | ⟨j, b⟩, hv⟩
    · fin_cases k
      · exact SimpleGraph.Reachable.rfl
      · exact hst
      · exact induced_reachable_of_adj hs hv adj_s_leaf
      · exact hst.trans (induced_reachable_of_adj ht hv adj_t_leaf)
    · cases b
      · exact induced_reachable_of_adj hs hv (adj_s_left j)
      · exact hst.trans (induced_reachable_of_adj ht hv (adj_right_t j).symm)
  exact G.connected_iff_exists_forall_reachable.mpr ⟨⟨terminalS, hs⟩, hall⟩

private theorem dominating_of_terminals {n : ℕ} {S : Finset (Vertex n)}
    (hs : terminalS ∈ S) (ht : terminalT ∈ S) : IsDominatingSet S := by
  intro v
  rcases v with k | ⟨i, b⟩
  · fin_cases k
    · exact Or.inl hs
    · exact Or.inl ht
    · exact Or.inr ⟨terminalS, hs, adj_s_leaf.symm⟩
    · exact Or.inr ⟨terminalT, ht, adj_t_leaf.symm⟩
  · cases b
    · exact Or.inr ⟨terminalS, hs, (adj_s_left i).symm⟩
    · exact Or.inr ⟨terminalT, ht, adj_right_t i⟩

/-- A connected dominating selection consists of both terminals and a selection
containing the two internal vertices of at least one path. -/
theorem connected_dominating_iff {n : ℕ} (S : Finset (Vertex n)) :
    IsConnectedDominatingSet S ↔
      terminalS ∈ S ∧ terminalT ∈ S ∧
        ∃ i : Fin n, pathVertex i false ∈ S ∧ pathVertex i true ∈ S := by
  constructor
  · intro h
    obtain ⟨hs, ht⟩ := terminals_mem h
    refine ⟨hs, ht, ?_⟩
    by_contra hcross
    have hno (i : Fin n) : ¬ (pathVertex i false ∈ S ∧ pathVertex i true ∈ S) :=
      fun hi => hcross ⟨i, hi⟩
    let G := (thetaGraph n).induce (↑S : Set (Vertex n))
    let label (v : (↑S : Set (Vertex n))) : Bool := cutSide v.val
    have hstep {u v : (↑S : Set (Vertex n))} (hadj : G.Adj u v) : label u = label v := by
      have hadj' : (thetaGraph n).Adj u.val v.val := hadj
      rcases hadj' with h | h
      · exact edge_cut_eq_of_no_cross hno u.property v.property h
      · exact (edge_cut_eq_of_no_cross hno v.property u.property h).symm
    have hlabel := reachable_label (G := G) label (fun _ _ hadj => hstep hadj)
      (h.1 ⟨terminalS, hs⟩ ⟨terminalT, ht⟩)
    exact Bool.false_ne_true hlabel
  · rintro ⟨hs, ht, hcross⟩
    exact ⟨connected_of_terminals_and_cross hs ht hcross, dominating_of_terminals hs ht⟩

end D5.S3.Combinatorics.Graph.PendantTheta
