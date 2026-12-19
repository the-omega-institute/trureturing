/- GID: D5/S3/Combinatorics/Graph/VertexDeletion/DabrowskiIndependentFeedback
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/VertexDeletion/DabrowskiIndependentFeedback
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic, mathlib/module/Mathlib.Combinatorics.SimpleGraph.LineGraph]
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/VertexDeletion/DabrowskiIndependentFeedback.openProblem2; instance=D5/S3/Combinatorics/Graph/VertexDeletion/DabrowskiIndependentFeedback.independent_certificate
   digest: A claw-free near-bipartite line graph has feedback minima four and five. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation

/-! # A claw-free graph with feedback minima four and five

Dabrowski, Johnson, Paesani, Paulusma and Zamaraev, Open Problem 2,
§5, p. 21 of the corrected journal proof (doi:10.1016/j.ejc.2023.103821).

The vertices label the edges of a path with four added chords. The two
deletion sets leave induced subgraphs that embed into a path. For each
lower bound, a complete bounded search rules out small sets that hit
the displayed cycle supports, imposing independence for the second bound.
-/

set_option autoImplicit false

namespace DabrowskiIndependentFeedback

open SimpleGraph

private abbrev Vertex := Fin 14
private abbrev RootVertex := Fin 11

/-- Path edges in order, followed by the four added edges. -/
private def endpoints : Vertex → RootVertex × RootVertex :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7),
    (7, 8), (8, 9), (9, 10), (1, 10), (2, 7), (3, 9), (6, 10)]

private def edge (i : Vertex) : Sym2 RootVertex :=
  s((endpoints i).1, (endpoints i).2)

private def SharesEndpoint (i j : Vertex) : Prop :=
  (endpoints i).1 = (endpoints j).1 ∨ (endpoints i).1 = (endpoints j).2 ∨
  (endpoints i).2 = (endpoints j).1 ∨ (endpoints i).2 = (endpoints j).2

/-- The line graph with its vertices labelled by the displayed edge indices. -/
private def graph : SimpleGraph Vertex where
  Adj i j := i ≠ j ∧ SharesEndpoint i j
  symm.symm i j h := by
    unfold SharesEndpoint at *
    grind

@[instance_reducible] private def graphAdjDecidable : DecidableRel graph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧
    ((endpoints i).1 = (endpoints j).1 ∨ (endpoints i).1 = (endpoints j).2 ∨
     (endpoints i).2 = (endpoints j).1 ∨ (endpoints i).2 = (endpoints j).2)))

private theorem sharesEndpoint_iff (i j : Vertex) :
    SharesEndpoint i j ↔ ∃ x, x ∈ edge i ∧ x ∈ edge j := by
  simp only [SharesEndpoint, edge, Sym2.mem_iff]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨_, Or.inl rfl, Or.inl h⟩
    · exact ⟨_, Or.inl rfl, Or.inr h⟩
    · exact ⟨_, Or.inr rfl, Or.inl h⟩
    · exact ⟨_, Or.inr rfl, Or.inr h⟩
  · rintro ⟨x, hx, hy⟩
    grind

private theorem clawFree : ¬ (starGraph (0 : Fin 4) ⊴ graph) := by
  rintro ⟨f⟩
  have spoke (i : Fin 4) (hi : i ≠ 0) : ∃ x, x ∈ edge (f 0) ∧ x ∈ edge (f i) := by
    have h : graph.Adj (f 0) (f i) := f.map_rel_iff.mpr (starGraph_center_adj hi.symm)
    exact (sharesEndpoint_iff _ _).mp h.2
  have leaves (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
      ¬ ∃ x, x ∈ edge (f i) ∧ x ∈ edge (f j) := by
    intro h
    have ha : graph.Adj (f i) (f j) :=
      ⟨f.injective.ne hij, (sharesEndpoint_iff _ _).mpr h⟩
    simpa [hi, hj] using f.map_rel_iff.mp ha
  obtain ⟨x, hx, hx₁⟩ := spoke 1 (by decide)
  obtain ⟨y, hy, hy₂⟩ := spoke 2 (by decide)
  obtain ⟨z, hz, hz₃⟩ := spoke 3 (by decide)
  have hxy : x ≠ y := fun h => leaves 1 2 (by decide) (by decide) (by decide) ⟨x, hx₁, h ▸ hy₂⟩
  have hxz : x ≠ z := fun h => leaves 1 3 (by decide) (by decide) (by decide) ⟨x, hx₁, h ▸ hz₃⟩
  have hyz : y ≠ z := fun h => leaves 2 3 (by decide) (by decide) (by decide) ⟨y, hy₂, h ▸ hz₃⟩
  simp only [edge, Sym2.mem_iff] at hx hy hz
  grind

def IsFeedback {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce ((S : Set V)ᶜ)).IsAcyclic

def IsIndependentFeedback {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsFeedback G S ∧ G.IsIndepSet (S : Set V)

def feedbackSizes {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {n | ∃ S : Finset V, IsFeedback G S ∧ S.card = n}

def independentFeedbackSizes {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {n | ∃ S : Finset V, IsIndependentFeedback G S ∧ S.card = n}

private theorem feedback_of_path_ranking (S : Finset Vertex) (rank : Vertex → Vertex)
    (hinj : Function.Injective rank)
    (hadj : ∀ i j, i ∉ S → j ∉ S → graph.Adj i j →
      ((rank i).val + 1 = (rank j).val ∨ (rank j).val + 1 = (rank i).val)) :
    IsFeedback graph S := by
  let f : graph.induce ((S : Set Vertex)ᶜ) →g pathGraph 14 :=
    ⟨fun i => rank i.val,
      fun {i j} h => pathGraph_adj.mpr (hadj i.val j.val i.property j.property h)⟩
  exact (isAcyclic_pathGraph 14).comap f (fun _ _ h => Subtype.ext (hinj h))

private def ordinaryDeletion : Finset Vertex := {10, 11, 12, 13}

private def independentDeletion : Finset Vertex := {0, 2, 4, 6, 9}

/-- Positions in the surviving path, with distinct unused positions for deleted vertices. -/
private def pathRank : Vertex → Vertex := ![9, 5, 10, 0, 11, 8, 12, 3, 2, 13, 6, 4, 1, 7]

attribute [local instance] graphAdjDecidable in
private theorem ordinary_witness : IsFeedback graph ordinaryDeletion ∧ ordinaryDeletion.card = 4 :=
  ⟨feedback_of_path_ranking ordinaryDeletion id Function.injective_id (by decide), by decide⟩

attribute [local instance] graphAdjDecidable in
private def hasNoAdjacentPair (S : Finset Vertex) : Bool :=
  decide (∀ i ∈ S, ∀ j ∈ S, ¬ graph.Adj i j)

attribute [local instance] graphAdjDecidable in
private theorem hasNoAdjacentPair_iff (S : Finset Vertex) :
    hasNoAdjacentPair S = true ↔ graph.IsIndepSet (S : Set Vertex) := by
  rw [hasNoAdjacentPair, decide_eq_true_iff, isIndepSet_iff]
  constructor
  · exact fun h _ hi _ hj _ => h _ hi _ hj
  · intro h i hi j hj hadj
    exact h hi hj hadj.ne hadj

attribute [local instance] graphAdjDecidable in
private theorem independent_witness :
    IsIndependentFeedback graph independentDeletion ∧ independentDeletion.card = 5 := by
  have hinj : ∀ i j : Vertex, pathRank i = pathRank j → i = j := by decide
  exact ⟨⟨feedback_of_path_ranking independentDeletion pathRank
    (fun _ _ h => hinj _ _ h) (by decide), (hasNoAdjacentPair_iff _).mp (by decide)⟩, by decide⟩

/-- The closed support repeats its starting vertex at the end. -/
private def CycleSupport {V : Type*} (G : SimpleGraph V) (vs : List V) : Prop :=
  ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ w.support = vs

private theorem cycle_support (v : Vertex) (vs : List Vertex)
    (hchain : (v :: (vs ++ [v])).IsChain graph.Adj)
    (hnodup : (vs ++ [v]).Nodup) (hlen : 2 ≤ vs.length) :
    CycleSupport graph (v :: (vs ++ [v])) := by
  let vertices := v :: (vs ++ [v])
  have hne : vertices ≠ [] := by simp [vertices]
  have hlast : vertices.getLast hne = v := by simp [vertices]
  let w : graph.Walk v v := (Walk.ofSupport vertices hne hchain).copy rfl hlast
  have hs : w.support = vertices :=
    (Walk.support_copy (Walk.ofSupport vertices hne hchain) rfl hlast).trans
      (Walk.support_ofSupport hne hchain)
  refine ⟨v, w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩, hs⟩
  · apply Walk.IsPath.mk'
    have hnil : ¬ w.Nil := by
      intro h
      have hlen' := h.length_eq_zero
      have h := w.length_support
      simp [hs, vertices, hlen'] at h
    rw [w.support_tail_of_not_nil hnil, hs]
    exact hnodup
  · have h := w.length_support
    rw [hs] at h
    simp [vertices] at h
    omega

private theorem hits_cycle {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (hS : IsFeedback G S) {vs : List V} (hvs : CycleSupport G vs) :
    ∃ v ∈ vs, v ∈ S := by
  classical
  obtain ⟨v, w, hw, rfl⟩ := hvs
  by_contra h
  have hretained : ∀ x ∈ w.support, x ∈ ((S : Set V)ᶜ) :=
    fun x hx hxS => h ⟨x, hx, hxS⟩
  let induced := w.induce ((S : Set V)ᶜ) hretained
  apply hS induced
  apply Walk.IsCycle.of_map (f := (Embedding.induce ((S : Set V)ᶜ)).toHom)
  simpa [induced] using hw

/-- Process the cycle supports in order. Branch on a vertex only when a support is unhit. -/
private def search {V : Type*} [DecidableEq V] (accept : Finset V → Bool) :
    List (List V) → ℕ → Finset V → Bool
  | [], _, chosen => accept chosen
  | vs :: rest, fuel, chosen =>
    if vs.any (fun v => decide (v ∈ chosen)) then search accept rest fuel chosen
    else match fuel with
      | 0 => false
      | n + 1 => vs.any (fun v => search accept rest n (insert v chosen))

/-- A feasible set that extends the chosen set within the budget gives a successful branch. -/
private theorem search_complete {V : Type*} [DecidableEq V]
    (accept : Finset V → Bool) (target : Finset V)
    (haccept : ∀ S ⊆ target, accept S = true)
    (cycles : List (List V)) (fuel : ℕ) (chosen : Finset V)
    (hsub : chosen ⊆ target) (hbudget : target.card ≤ chosen.card + fuel)
    (hhits : ∀ vs ∈ cycles, ∃ v ∈ vs, v ∈ target) :
    search accept cycles fuel chosen = true := by
  induction cycles generalizing fuel chosen with
  | nil => exact haccept chosen hsub
  | cons vs rest ih =>
    have hrest : ∀ ws ∈ rest, ∃ v ∈ ws, v ∈ target :=
      fun ws hws => hhits ws (List.mem_cons_of_mem _ hws)
    by_cases already : vs.any (fun v => decide (v ∈ chosen)) = true
    · simp only [search, already, ite_true]
      exact ih fuel chosen hsub hbudget hrest
    · obtain ⟨v, hv, hvtarget⟩ := hhits vs List.mem_cons_self
      have hvnew : v ∉ chosen := fun h => already (List.any_eq_true.mpr ⟨v, hv, by simp [h]⟩)
      simp only [search, already]
      cases fuel with
      | zero =>
        have heq := Finset.eq_of_subset_of_card_le hsub (by simpa using hbudget)
        exact (hvnew (heq.symm ▸ hvtarget)).elim
      | succ n =>
        apply List.any_eq_true.mpr
        refine ⟨v, hv, ih n (insert v chosen) (Finset.insert_subset hvtarget hsub) ?_ hrest⟩
        rw [Finset.card_insert_of_notMem hvnew]
        omega

private def triangles : List (List Vertex) :=
  [[0, 1, 10, 0], [1, 2, 11, 1], [2, 3, 12, 2], [5, 6, 13, 5],
   [6, 7, 11, 6], [8, 9, 12, 8], [9, 10, 13, 9]]

private def longerCycles : List (List Vertex) :=
  [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1], [1, 10, 13, 5, 4, 3, 12, 8, 7, 11, 1],
   [2, 3, 4, 5, 6, 11, 2], [2, 11, 7, 8, 12, 2], [3, 4, 5, 13, 9, 12, 3],
   [6, 7, 8, 9, 13, 6]]

attribute [local instance] graphAdjDecidable in
private theorem triangle_supports : ∀ vs ∈ triangles, CycleSupport graph vs := by
  intro vs hv
  simp only [triangles, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h | h | h | h | h | h | h <;> subst vs
  · exact cycle_support 0 [1, 10] (by decide) (by decide) (by decide)
  · exact cycle_support 1 [2, 11] (by decide) (by decide) (by decide)
  · exact cycle_support 2 [3, 12] (by decide) (by decide) (by decide)
  · exact cycle_support 5 [6, 13] (by decide) (by decide) (by decide)
  · exact cycle_support 6 [7, 11] (by decide) (by decide) (by decide)
  · exact cycle_support 8 [9, 12] (by decide) (by decide) (by decide)
  · exact cycle_support 9 [10, 13] (by decide) (by decide) (by decide)

attribute [local instance] graphAdjDecidable in
private theorem longer_cycle_supports : ∀ vs ∈ longerCycles, CycleSupport graph vs := by
  intro vs hv
  simp only [longerCycles, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h | h | h | h | h | h <;> subst vs
  · exact cycle_support 1 [2, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide) (by decide)
  · exact cycle_support 1 [10, 13, 5, 4, 3, 12, 8, 7, 11] (by decide) (by decide) (by decide)
  · exact cycle_support 2 [3, 4, 5, 6, 11] (by decide) (by decide) (by decide)
  · exact cycle_support 2 [11, 7, 8, 12] (by decide) (by decide) (by decide)
  · exact cycle_support 3 [4, 5, 13, 9, 12] (by decide) (by decide) (by decide)
  · exact cycle_support 6 [7, 8, 9, 13] (by decide) (by decide) (by decide)

private theorem ordinary_certificate : search (fun _ => true) triangles 3 ∅ = false := by decide

private theorem independent_certificate :
    search hasNoAdjacentPair (triangles ++ longerCycles) 4 ∅ = false := by decide

private theorem ordinary_lower (S : Finset Vertex) (hS : IsFeedback graph S) : 4 ≤ S.card := by
  by_contra h
  have hs := search_complete (fun _ => true) S (fun _ _ => rfl) triangles 3 ∅
    (Finset.empty_subset S) (by simpa using (show S.card ≤ 3 by omega))
    (fun vs hv => hits_cycle graph S hS (triangle_supports vs hv))
  rw [ordinary_certificate] at hs
  contradiction

private theorem independent_lower (S : Finset Vertex) (hS : IsIndependentFeedback graph S) :
    5 ≤ S.card := by
  by_contra h
  have hsub : ∀ T ⊆ S, hasNoAdjacentPair T = true := by
    intro T hTS
    apply (hasNoAdjacentPair_iff T).mpr
    exact hS.2.mono hTS
  have hs := search_complete hasNoAdjacentPair S hsub (triangles ++ longerCycles) 4 ∅
    (Finset.empty_subset S) (by simpa using (show S.card ≤ 4 by omega)) (by
      intro vs hvs
      rcases List.mem_append.mp hvs with ht | hl
      · exact hits_cycle graph S hS.1 (triangle_supports vs ht)
      · exact hits_cycle graph S hS.1 (longer_cycle_supports vs hl))
  rw [independent_certificate] at hs
  contradiction

private theorem ordinary_minimum : IsLeast (feedbackSizes graph) 4 := by
  refine ⟨⟨ordinaryDeletion, ordinary_witness⟩, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact ordinary_lower S hS

private theorem independent_minimum : IsLeast (independentFeedbackSizes graph) 5 := by
  refine ⟨⟨independentDeletion, independent_witness⟩, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact independent_lower S hS

/-- Positive answer to Dabrowski et al., Open Problem 2. -/
theorem openProblem2 :
    ∃ (G : SimpleGraph (Fin 14)) (ordinary independent : ℕ),
      ¬ (starGraph (0 : Fin 4) ⊴ G) ∧
      (∃ S : Finset (Fin 14), IsIndependentFeedback G S) ∧
      IsLeast (feedbackSizes G) ordinary ∧ IsLeast (independentFeedbackSizes G) independent ∧
      ordinary < independent :=
  ⟨graph, 4, 5, clawFree, ⟨independentDeletion, independent_witness.1⟩,
    ordinary_minimum, independent_minimum, by decide⟩

end DabrowskiIndependentFeedback
