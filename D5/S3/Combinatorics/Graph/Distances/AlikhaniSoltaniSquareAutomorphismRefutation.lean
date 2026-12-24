/- GID: D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Bipartite, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Diam]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.claim; result=D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.result; claim=D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.claim
   digest: A six-cycle with a leaf refutes both automorphism clauses of Conjecture 2.17. -/

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace AlikhaniSoltaniSquareAutomorphismRefutation

open SimpleGraph
open scoped ENat

/-- The graph square on the original vertex type. -/
def square {V : Type} (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ 2
  symm := ⟨fun u v h => ⟨h.1.symm, by simpa only [edist_comm (u := v) (v := u)] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Graph automorphisms viewed as permutations of the common vertex type. -/
def automorphisms {V : Type} (G : SimpleGraph V) : Set (Equiv.Perm V) :=
  Set.range (fun f : G ≃g G => f.toEquiv)

private def clauseI : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
    G.radius < G.ediam → G.ediam ≤ 2 * G.radius - 2 →
    automorphisms G = automorphisms (square G)

private def clauseII : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
    G.IsBipartite → 2 < G.radius →
    automorphisms G = automorphisms (square G)

/-- Both implications in Alikhani and Soltani's Conjecture 2.17. -/
def claim : Prop := clauseI ∧ clauseII

private abbrev Vertex := Fin 7

private def edge (u v : Vertex) : Prop :=
  (min u.val v.val, max u.val v.val) ∈
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5), (0, 6)] : List (ℕ × ℕ))

private instance (u v : Vertex) : Decidable (edge u v) := inferInstanceAs (Decidable (_ ∈ _))

private def graph : SimpleGraph Vertex where
  Adj := edge
  symm := by
    constructor
    intro u v
    unfold edge
    rw [min_comm, max_comm]
    exact id
  loopless := ⟨by decide⟩

private instance (u v : Vertex) : Decidable (graph.Adj u v) := inferInstanceAs (Decidable (edge u v))

private def labels : Vertex → Vertex → ℕ :=
  ![![0, 1, 2, 3, 2, 1, 1],
    ![1, 0, 1, 2, 3, 2, 2],
    ![2, 1, 0, 1, 2, 3, 3],
    ![3, 2, 1, 0, 1, 2, 4],
    ![2, 3, 2, 1, 0, 1, 3],
    ![1, 2, 3, 2, 1, 0, 2],
    ![1, 2, 3, 4, 3, 2, 0]]

private theorem labels_self : ∀ u, labels u u = 0 := by decide

private theorem labels_step : ∀ t u v, graph.Adj u v → labels u t ≤ labels v t + 1 := by decide

private theorem labels_descend : ∀ u t, u ≠ t →
    ∃ v, graph.Adj u v ∧ labels u t = labels v t + 1 := by decide

-- A label can drop by at most one per edge of any Mathlib walk.
private theorem lower {u t : Vertex} (p : graph.Walk u t) : labels u t ≤ p.length := by
  induction p with
  | nil => simp [labels_self]
  | @cons u v t h p ih =>
      exact (labels_step t u v h).trans (Nat.succ_le_succ ih)

-- Following a descending edge gives a Mathlib walk that attains the label.
private theorem attaining (t : Vertex) : ∀ n u, labels u t = n →
    ∃ p : graph.Walk u t, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro u hu
    by_cases h : u = t
    · subst u
      exact ⟨.nil, rfl⟩
    · obtain ⟨v, _, hv⟩ := labels_descend u t h
      omega
  | succ n ih =>
    intro u hu
    have h : u ≠ t := by
      rintro rfl
      simp [labels_self] at hu
    obtain ⟨v, hadj, hv⟩ := labels_descend u t h
    obtain ⟨p, hp⟩ := ih v (by omega)
    exact ⟨.cons hadj p, by simp [hp]⟩

private theorem edist_eq_labels (u t : Vertex) : graph.edist u t = (labels u t : ℕ∞) := by
  obtain ⟨p, hp⟩ := attaining t _ u rfl
  obtain ⟨q, hq⟩ := (show graph.Reachable u t from ⟨p⟩).exists_walk_length_eq_edist
  apply le_antisymm
  · simpa [hp] using p.edist_le
  · rw [← hq]
    exact_mod_cast lower q

private theorem connected : graph.Connected where
  preconnected u t := by
    obtain ⟨p, _⟩ := attaining t _ u rfl
    exact ⟨p⟩

private def eccentricityLabels : Vertex → ℕ := ![3, 3, 3, 4, 3, 3, 4]

private theorem eccentricities (u : Vertex) : graph.eccent u = (eccentricityLabels u : ℕ∞) := by
  have upper : ∀ x y, labels x y ≤ eccentricityLabels x := by decide
  have attained : ∀ x, ∃ y, labels x y = eccentricityLabels x := by decide
  obtain ⟨v, hv⟩ := attained u
  apply le_antisymm
  · apply (eccent_le_iff u _).mpr
    intro w
    rw [edist_eq_labels]
    exact_mod_cast upper u w
  · rw [← hv, ← edist_eq_labels]
    exact edist_le_eccent

private theorem radius : graph.radius = 3 := by
  obtain ⟨u, hu⟩ := exists_eccent_eq_radius (G := graph)
  apply le_antisymm
  · exact (radius_le_eccent (G := graph) (u := 0)).trans_eq (by rw [eccentricities]; rfl)
  · rw [← hu, eccentricities]
    exact_mod_cast (show ∀ x, 3 ≤ eccentricityLabels x by decide) u

private theorem diameter : graph.ediam = 4 := by
  obtain ⟨u, hu⟩ := exists_eccent_eq_ediam_of_finite (G := graph)
  apply le_antisymm
  · rw [← hu, eccentricities]
    exact_mod_cast (show ∀ x, eccentricityLabels x ≤ 4 by decide) u
  · exact (show (4 : ℕ∞) = graph.eccent 3 by rw [eccentricities]; rfl).le.trans eccent_le_ediam

private theorem bipartition :
    graph.IsBipartiteWith ({0, 2, 4} : Set Vertex) ({1, 3, 5, 6} : Set Vertex) := by
  refine ⟨Set.disjoint_left.mpr ?_, ?_⟩
  · intro u
    fin_cases u <;> simp
  · intro u v
    fin_cases u <;> fin_cases v <;> decide

private def permutation : Equiv.Perm Vertex :=
  (Equiv.swap 0 1).trans (Equiv.swap 3 4)

private theorem square_adjacency (u v : Vertex) :
    (square graph).Adj u v ↔ u ≠ v ∧ labels u v ≤ 2 := by
  change (u ≠ v ∧ graph.edist u v ≤ 2) ↔ _
  rw [edist_eq_labels]
  norm_cast

private def squareAutomorphism : square graph ≃g square graph where
  toEquiv := permutation
  map_rel_iff' := by
    intro u v
    change (square graph).Adj (permutation u) (permutation v) ↔ (square graph).Adj u v
    rw [square_adjacency, square_adjacency]
    exact (show ∀ x y, (permutation x ≠ permutation y ∧ labels (permutation x) (permutation y) ≤ 2) ↔
      (x ≠ y ∧ labels x y ≤ 2) by decide) u v

private theorem not_original_automorphism : permutation ∉ automorphisms graph := by
  rintro ⟨f, hf⟩
  have h := (Iso.map_adj_iff f).mpr (show graph.Adj 0 6 by decide)
  change graph.Adj (f.toEquiv 0) (f.toEquiv 6) at h
  change f.toEquiv = permutation at hf
  rw [hf] at h
  exact (show ¬ graph.Adj (permutation 0) (permutation 6) by decide) h

private theorem unequal : automorphisms graph ≠ automorphisms (square graph) := by
  intro h
  apply not_original_automorphism
  rw [h]
  exact ⟨squareAutomorphism, rfl⟩

private theorem refutes_clauseI : ¬ clauseI := by
  intro h
  apply unequal
  exact h Vertex graph connected (by rw [radius, diameter]; decide)
    (by rw [radius, diameter]; decide)

private theorem refutes_clauseII : ¬ clauseII := by
  intro h
  apply unequal
  exact h Vertex graph connected bipartition.isBipartite (by rw [radius]; decide)

/-- The same seven-vertex witness refutes each clause of Conjecture 2.17. -/
theorem result : Not claim := by
  have neither : ¬ (clauseI ∨ clauseII) :=
    fun h => h.elim refutes_clauseI refutes_clauseII
  exact fun h => neither (.inl h.1)

end AlikhaniSoltaniSquareAutomorphismRefutation
