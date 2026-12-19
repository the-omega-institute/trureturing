/- GID: D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix.result; instance=D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix.example84Accepted
   digest: A finite simple graph is isomorphic to its double clique-dual and differs on its original labels. -/

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.List.Sublists
import Mathlib.Order.CompleteLattice.Finset

/-!
# Boros et al., Question 6 (arXiv:2405.10789v2)
The graph in Example 8.4, with its original vertex labels, is isomorphic
to its double clique-dual by (1 6)(3 5), but differs on edge {4, 6}.
-/

namespace BorosQuestionSix

open Finset

set_option autoImplicit false

/-- Inclusion-maximal clique, using mathlib's pairwise adjacency predicate. -/
private def IsMaximalClique {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  Maximal (fun t : Finset (Fin n) => G.IsClique (t : Set (Fin n))) s

/-- A set meeting every inclusion-maximal clique. -/
private def IsCliqueTransversal {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ t : Finset (Fin n), IsMaximalClique G t → ∃ v ∈ s, v ∈ t

/-- Inclusion-minimal clique transversal. -/
private def IsMinimalCliqueTransversal {n : ℕ}
    (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  Minimal (IsCliqueTransversal G) s

/-- The clique-dual has the same vertices, with edges given by co-occurrence
in an inclusion-minimal clique transversal (Section 3.1). -/
def cliqueDual {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ s : Finset (Fin n), IsMinimalCliqueTransversal G s ∧ u ∈ s ∧ v ∈ s
  symm := ⟨by
    rintro u v ⟨hne, s, hs, hu, hv⟩
    exact ⟨hne.symm, s, hs, hv, hu⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

variable {n : ℕ}

/-- The graph whose edges are the distinct pairs appearing together in a list. -/
private def graphOfFamily (family : List (List (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ s ∈ family, u ∈ s ∧ v ∈ s
  symm := ⟨by
    rintro u v ⟨hne, s, hs, hu, hv⟩
    exact ⟨hne.symm, s, hs, hv, hu⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

private def pairAdj (family : List (List (Fin n))) (u v : Fin n) : Bool :=
  (u != v) && family.any (fun s => s.contains u && s.contains v)

private theorem pairAdj_spec (family : List (List (Fin n))) (u v : Fin n) :
    pairAdj family u v = true ↔ (graphOfFamily family).Adj u v := by
  simp [pairAdj, graphOfFamily]

private def cliqueTest (family : List (List (Fin n))) (s : List (Fin n)) : Bool :=
  s.all (fun u => s.all (fun v => (u == v) || pairAdj family u v))

private theorem cliqueTest_spec (family : List (List (Fin n))) (s : List (Fin n)) :
    cliqueTest family s = true ↔ (graphOfFamily family).IsClique (s.toFinset : Set (Fin n)) := by
  classical
  simp only [cliqueTest, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, pairAdj_spec,
    SimpleGraph.isClique_iff, Set.Pairwise, mem_coe, List.mem_toFinset, Classical.or_iff_not_imp_left]

private def maximalTest (family : List (List (Fin n))) (s : List (Fin n)) : Bool :=
  cliqueTest family s &&
    (List.finRange n).all (fun v => s.contains v || !cliqueTest family (v :: s))

private theorem maximalTest_spec (family : List (List (Fin n))) (s : List (Fin n)) :
    maximalTest family s = true ↔ IsMaximalClique (graphOfFamily family) s.toFinset := by
  classical
  unfold IsMaximalClique
  rw [maximal_iff_forall_insert (fun {_ _} ht hst => ht.subset (coe_subset.mpr hst))]
  simp only [maximalTest, Bool.and_eq_true_iff, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, cliqueTest_spec,
    List.mem_finRange, true_implies, Classical.or_iff_not_imp_left, List.mem_toFinset,
    List.toFinset_cons]

private theorem subsetRepresentative (s : Finset (Fin n)) :
    ∃ xs ∈ (List.finRange n).sublists, xs.toFinset = s := by
  refine ⟨(List.finRange n).filter (fun v => decide (v ∈ s)), ?_, ?_⟩
  · exact List.mem_sublists.mpr (List.filter_sublist)
  · ext v
    simp

private def maximalCliques (family : List (List (Fin n))) : List (List (Fin n)) :=
  (List.finRange n).sublists.filter (maximalTest family)

private theorem maximalCliques_spec (family : List (List (Fin n))) (s : Finset (Fin n)) :
    (∃ xs ∈ maximalCliques family, xs.toFinset = s) ↔ IsMaximalClique (graphOfFamily family) s := by
  constructor
  · rintro ⟨xs, hxs, rfl⟩
    exact (maximalTest_spec family xs).mp (List.mem_filter.mp hxs).2
  · intro hs
    obtain ⟨xs, hxs, rfl⟩ := subsetRepresentative s
    exact ⟨xs, List.mem_filter.mpr ⟨hxs, (maximalTest_spec family xs).mpr hs⟩, rfl⟩

private def hitsTest (cliques : List (List (Fin n))) (s : List (Fin n)) : Bool :=
  cliques.all (fun t => s.any t.contains)

private theorem hitsTest_spec (family : List (List (Fin n))) (s : List (Fin n)) :
    hitsTest (maximalCliques family) s = true ↔
      IsCliqueTransversal (graphOfFamily family) s.toFinset := by
  simp only [hitsTest, List.all_eq_true, List.any_eq_true, List.contains_iff_mem,
    IsCliqueTransversal, List.mem_toFinset]
  constructor
  · intro h t ht
    obtain ⟨xs, hxs, rfl⟩ := (maximalCliques_spec family t).mpr ht
    simpa only [List.mem_toFinset] using h xs hxs
  · intro h xs hxs
    have ht := (maximalCliques_spec family xs.toFinset).mp ⟨xs, hxs, rfl⟩
    simpa only [List.mem_toFinset] using h xs.toFinset ht

private def minimalTest (cliques : List (List (Fin n))) (s : List (Fin n)) : Bool :=
  hitsTest cliques s && s.all (fun v => !hitsTest cliques (s.filter (· != v)))

private theorem minimalTest_spec (family : List (List (Fin n))) (s : List (Fin n)) :
    minimalTest (maximalCliques family) s = true ↔
      IsMinimalCliqueTransversal (graphOfFamily family) s.toFinset := by
  have erase (v : Fin n) : (s.filter (· != v)).toFinset = s.toFinset.erase v := by
    ext u
    simp [and_comm]
  unfold IsMinimalCliqueTransversal
  rw [minimal_iff_forall_erase (fun {_ _} ht hts c hc => by
    obtain ⟨v, hv, hvc⟩ := ht c hc
    exact ⟨v, hts hv, hvc⟩)]
  simp only [minimalTest, Bool.and_eq_true_iff, List.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, hitsTest_spec, erase, List.mem_toFinset]

private def dualFamily (family : List (List (Fin n))) : List (List (Fin n)) :=
  let cliques := maximalCliques family
  (List.finRange n).sublists.filter (minimalTest cliques)

private theorem dualFamily_spec (family : List (List (Fin n))) :
    cliqueDual (graphOfFamily family) = graphOfFamily (dualFamily family) := by
  ext u v
  change (u ≠ v ∧ ∃ s, IsMinimalCliqueTransversal (graphOfFamily family) s ∧ u ∈ s ∧ v ∈ s) ↔
    (u ≠ v ∧ ∃ xs ∈ dualFamily family, u ∈ xs ∧ v ∈ xs)
  constructor
  · rintro ⟨hne, s, hs, hu, hv⟩
    obtain ⟨xs, hxs, rfl⟩ := subsetRepresentative s
    exact ⟨hne, xs, List.mem_filter.mpr ⟨hxs, (minimalTest_spec family xs).mpr hs⟩,
      List.mem_toFinset.mp hu, List.mem_toFinset.mp hv⟩
  · rintro ⟨hne, xs, hxs, hu, hv⟩
    exact ⟨hne, xs.toFinset, (minimalTest_spec family xs).mp (List.mem_filter.mp hxs).2,
      List.mem_toFinset.mpr hu, List.mem_toFinset.mpr hv⟩

/-- Check a proposed relabeling and an edge lost after two duals. -/
private def checksDoubleDual (family : List (List (Fin n))) (relabel : Equiv.Perm (Fin n))
    (u v : Fin n) : Bool :=
  let twice := dualFamily (dualFamily family)
  let vertices := List.finRange n
  (vertices.all (fun a => vertices.all (fun b =>
    pairAdj family a b == pairAdj twice (relabel a) (relabel b)))) &&
    (pairAdj family u v && !pairAdj twice u v)

private theorem checksDoubleDual_sound (family : List (List (Fin n)))
    (relabel : Equiv.Perm (Fin n)) (u v : Fin n)
    (accepted : checksDoubleDual family relabel u v = true) :
    let G := graphOfFamily family
    let dualTwice := cliqueDual (cliqueDual G)
    Nonempty (G ≃g dualTwice) ∧ dualTwice ≠ G := by
  change Nonempty (graphOfFamily family ≃g cliqueDual (cliqueDual (graphOfFamily family))) ∧
    cliqueDual (cliqueDual (graphOfFamily family)) ≠ graphOfFamily family
  rw [dualFamily_spec, dualFamily_spec]
  obtain ⟨iso, difference⟩ := Bool.and_eq_true_iff.mp accepted
  refine ⟨⟨{ toEquiv := relabel, map_rel_iff' := ?_ }⟩, ?_⟩
  · intro a b
    have hab := List.all_eq_true.mp (List.all_eq_true.mp iso a (List.mem_finRange a))
      b (List.mem_finRange b)
    rw [← pairAdj_spec, ← pairAdj_spec, beq_iff_eq.mp hab]
  · intro heq
    obtain ⟨original, missing⟩ := Bool.and_eq_true_iff.mp difference
    have originalAdj := (pairAdj_spec family u v).mp original
    have doubleAdj : (graphOfFamily (dualFamily (dualFamily family))).Adj u v :=
      heq.symm ▸ originalAdj
    have present := (pairAdj_spec (dualFamily (dualFamily family)) u v).mpr doubleAdj
    simp [present] at missing

/-- The labeled edge set from Example 8.4. -/
private def sourceEdges : List (List (Fin 9)) :=
  [[0,3], [0,5], [0,7], [0,8], [1,6], [1,8], [2,3], [2,4], [2,5], [2,8],
   [3,4], [3,7], [4,5], [4,6], [4,7], [4,8], [5,6], [5,7], [6,7], [6,8], [7,8]]

/-- The permutation (1 6)(3 5). -/
private def relabel : Equiv.Perm (Fin 9) := (Equiv.swap 1 6).trans (Equiv.swap 3 5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
set_option cbv.maxSteps 500000 in
private theorem example84Accepted : checksDoubleDual sourceEdges relabel 4 6 = true := by
  cbv

/-- A finite nonempty simple graph is isomorphic to its double clique-dual and
unequal to it on the given vertex set. -/
theorem result :
    ∃ (n : ℕ) (H : SimpleGraph (Fin (n + 1))),
      let dualTwice := cliqueDual (cliqueDual H)
      Nonempty (H ≃g dualTwice) ∧ dualTwice ≠ H := by
  exact ⟨8, graphOfFamily sourceEdges, checksDoubleDual_sound sourceEdges relabel 4 6
    example84Accepted⟩

end BorosQuestionSix
