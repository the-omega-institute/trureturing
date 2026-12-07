/- GID: D5/S3/Combinatorics/Graph/SpanningTree/HaProblem41
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpanningTree/HaProblem41
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtremal]
   utility: none
   digest: Ha's adjacent-degree spanning-tree theorem and its rounded integer threshold. -/

import D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtremal

/-! # Ha's Problem 4.1

We prove the degree-sum implication in Pham Hoang Ha, *Spanning tree with bounded
degree sum of two adjacent vertices*, [arXiv:2611.01020v1, Problem 4.1](
https://arxiv.org/html/2611.01020v1#S4.Thmtheorem1). The contrapositive yields
a sufficient integer threshold with a rounded-down term.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

noncomputable local instance (G : SimpleGraph V) : DecidableRel G.Adj :=
  Classical.decRel _

/-- The integer threshold is one more than the degree sum of the independent
witness guaranteed when no bounded spanning tree exists. -/
theorem exists_bounded_spanning_tree_of_integer_degree_sum
    (hk : 2 ≤ k) (hG : G.Connected)
    (hsum : ∀ I : Finset V, G.IsIndepSet (I : Set V) → #I = k + 1 →
      (Fintype.card V - 2) + (Fintype.card V - 2) / k + 1 ≤ ∑ v ∈ I, G.degree v) :
    ∃ T ≤ G, T.IsTree ∧ AdjacentDegreeBound k T := by
  by_contra hno
  obtain ⟨I, hI, hcard, hbound⟩ :=
    exists_independent_degree_sum_le_of_no_bounded_spanning_tree hk hG hno
  exact (not_lt_of_ge hbound) (hsum I hI hcard)

/-- Ha's Problem 4.1. Multiplication by the positive integer `k` clears the
denominator in the published hypothesis. The premise is vacuous when the graph
has no independent set of size `k + 1`. -/
theorem ha_problem_4_1 (hk : 2 ≤ k) (hG : G.Connected)
    (hsum : ∀ I : Finset V, G.IsIndepSet (I : Set V) → #I = k + 1 →
      (k + 1 : ℤ) * ((Fintype.card V : ℤ) - 2) + k ≤
        (k : ℤ) * (∑ v ∈ I, G.degree v : ℕ)) :
    ∃ T ≤ G, T.IsTree ∧ AdjacentDegreeBound k T := by
  apply exists_bounded_spanning_tree_of_integer_degree_sum hk hG
  intro I hI hcard
  have hn : 2 ≤ Fintype.card V := by have := I.card_le_univ; omega
  have hscaled : (k + 1) * (Fintype.card V - 2) + k ≤ k * (∑ v ∈ I, G.degree v) := by
    have h := hsum I hI hcard
    rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_sub hn] at h
    exact_mod_cast h
  have hfloor : ((Fintype.card V - 2) / k) * k ≤ Fintype.card V - 2 :=
    Nat.div_mul_le_self _ _
  refine (Nat.mul_le_mul_left_iff (by omega : 0 < k)).mp ?_
  rw [Nat.add_mul] at hscaled
  rw [Nat.mul_add, Nat.mul_add, mul_one, mul_comm k ((Fintype.card V - 2) / k)]
  omega

end D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
