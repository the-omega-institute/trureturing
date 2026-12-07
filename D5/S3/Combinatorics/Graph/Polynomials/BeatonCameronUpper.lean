/- GID: D5/S3/Combinatorics/Graph/Polynomials/BeatonCameronUpper
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/BeatonCameronUpper
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The balanced complete bipartite comparison for triangle-free graphs. -/

import D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots
import D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion
import D5.S3.Combinatorics.Graph.LinearForests.FiniteForestCatalan
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Twin-class merging and bipartition balancing on a common greatest-root interval. -/

set_option autoImplicit false

open scoped BigOperators Classical

open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots (independenceEval)
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion

namespace D5.S3.Combinatorics.Graph.Polynomials.BeatonCameronUpper

namespace IndependencePolynomialSymmetrization

open D5.S3.StatisticalMechanics.HardCore
open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots (independenceEval)

variable {V : Type*}

/-- Send the open-neighborhood class of `b` to `a` and fix its complement. -/
noncomputable def replaceTwinClassMap (G : SimpleGraph V) (a b v : V) : V :=
  if G.neighborSet v = G.neighborSet b then a else v

/-- Replace the whole class of `b` by copies of `a` on the same vertex type. -/
noncomputable def replaceTwinClass (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  G.comap (replaceTwinClassMap G a b)

/-- Count the distinct open neighborhoods represented in the graph. -/
noncomputable def neighborhoodClassCount [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.image G.neighborSet).card

theorem neighborSet_replaceTwinClass (G : SimpleGraph V) (a b v : V) :
    (replaceTwinClass G a b).neighborSet v =
      Set.preimage (replaceTwinClassMap G a b) (G.neighborSet (replaceTwinClassMap G a b v)) :=
  rfl

private theorem not_adj_of_neighborSet_eq (G : SimpleGraph V) {u v : V}
    (h : G.neighborSet u = G.neighborSet v) : ¬ G.Adj u v := by
  intro huv
  have hv : v ∈ G.neighborSet u := huv
  rw [h] at hv
  exact G.irrefl hv

/-- The induced graph on the complement of the replaced class is preserved. -/
theorem replaceTwinClass_adj_outside (G : SimpleGraph V) (a b : V) {u v : V}
    (hu : G.neighborSet u ≠ G.neighborSet b) (hv : G.neighborSet v ≠ G.neighborSet b) :
    (replaceTwinClass G a b).Adj u v ↔ G.Adj u v := by
  simp only [replaceTwinClass, SimpleGraph.comap_adj, replaceTwinClassMap,
    if_neg hu, if_neg hv]

/-- Old neighborhood classes cannot split under replacement. -/
theorem replaceTwinClass_preserves_neighborSet_eq (G : SimpleGraph V) (a b : V) {u v : V}
    (huv : G.neighborSet u = G.neighborSet v) :
    (replaceTwinClass G a b).neighborSet u = (replaceTwinClass G a b).neighborSet v := by
  simp only [neighborSet_replaceTwinClass]
  by_cases hu : G.neighborSet u = G.neighborSet b
  · have hv := huv.symm.trans hu
    simp only [replaceTwinClassMap, if_pos hu, if_pos hv]
  · have hv : G.neighborSet v ≠ G.neighborSet b := fun h ↦ hu (huv.trans h)
    have hp := congrArg (Set.preimage (replaceTwinClassMap G a b)) huv
    simpa only [replaceTwinClassMap, if_neg hu, if_neg hv] using hp

/-- The two selected representatives are twins after replacement. -/
theorem replaceTwinClass_merges (G : SimpleGraph V) (a b : V) :
    (replaceTwinClass G a b).neighborSet a = (replaceTwinClass G a b).neighborSet b := by
  have ha : replaceTwinClassMap G a b a = a := by simp [replaceTwinClassMap]
  have hb : replaceTwinClassMap G a b b = a := by simp [replaceTwinClassMap]
  simp only [neighborSet_replaceTwinClass, ha, hb]

/-- The source keeps its original neighborhood exactly when the representatives are nonadjacent. -/
theorem neighborSet_replaceTwinClass_source_eq_iff (G : SimpleGraph V) (a b : V) :
    (replaceTwinClass G a b).neighborSet a = G.neighborSet a ↔ ¬ G.Adj a b := by
  constructor
  · intro h hab
    apply not_adj_of_neighborSet_eq _ (replaceTwinClass_merges G a b)
    change b ∈ (replaceTwinClass G a b).neighborSet a
    rw [h]
    exact hab
  · intro hab
    have ha : replaceTwinClassMap G a b a = a := by simp [replaceTwinClassMap]
    apply Set.ext
    intro v
    change G.Adj (replaceTwinClassMap G a b a) (replaceTwinClassMap G a b v) ↔ G.Adj a v
    rw [ha]
    by_cases hv : G.neighborSet v = G.neighborSet b
    · have hav : ¬ G.Adj a v := by
        intro h
        have hmem : a ∈ G.neighborSet v := h.symm
        rw [hv] at hmem
        exact hab (G.adj_symm hmem)
      simp only [replaceTwinClassMap, if_pos hv, G.irrefl, hav]
    · simp only [replaceTwinClassMap, if_neg hv]

/-- A clique projects injectively through the vertex map, by looplessness. -/
theorem cliqueFree_replaceTwinClass (G : SimpleGraph V) (a b : V) {n : ℕ}
    (hG : G.CliqueFree n) : (replaceTwinClass G a b).CliqueFree n := by
  intro S hS
  let f := replaceTwinClassMap G a b
  have hinj : Set.InjOn f (S : Set V) := by
    intro u hu v hv huv
    by_contra hne
    have hadj : G.Adj (f u) (f v) := hS.isClique hu hv hne
    exact hadj.ne huv
  apply hG (S.image f)
  refine ⟨?_, (Finset.card_image_of_injOn hinj).trans hS.card_eq⟩
  intro u hu v hv huv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
  exact hS.isClique hp hq (fun h ↦ huv (congrArg f h))

/-- All new neighborhoods are preimages of old neighborhoods other than that of `b`. -/
theorem neighborSets_replaceTwinClass [Fintype V] (G : SimpleGraph V) (a b : V)
    (hab : G.neighborSet a ≠ G.neighborSet b) :
    Finset.univ.image (replaceTwinClass G a b).neighborSet =
      ((Finset.univ.image G.neighborSet).erase (G.neighborSet b)).image
        (Set.preimage (replaceTwinClassMap G a b)) := by
  let f := replaceTwinClassMap G a b
  apply Finset.ext
  intro N
  constructor
  · intro hN
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hN
    have hfv : G.neighborSet (f v) ≠ G.neighborSet b := by
      by_cases hv : G.neighborSet v = G.neighborSet b
      · simpa only [f, replaceTwinClassMap, if_pos hv] using hab
      · simpa only [f, replaceTwinClassMap, if_neg hv] using hv
    exact Finset.mem_image.mpr
      ⟨G.neighborSet (f v), Finset.mem_erase.mpr
        ⟨hfv, Finset.mem_image_of_mem _ (Finset.mem_univ (f v))⟩,
        (neighborSet_replaceTwinClass G a b v).symm⟩
  · intro hN
    obtain ⟨N₀, hN₀, rfl⟩ := Finset.mem_image.mp hN
    obtain ⟨hne, hN₀⟩ := Finset.mem_erase.mp hN₀
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hN₀
    have hfv : f v = v := by simp only [f, replaceTwinClassMap, if_neg hne]
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, by
      rw [neighborSet_replaceTwinClass]
      change Set.preimage f (G.neighborSet (f v)) = Set.preimage f (G.neighborSet v)
      rw [hfv]⟩

theorem neighborhoodClassCount_replaceTwinClass_lt [Fintype V] (G : SimpleGraph V) (a b : V)
    (hab : G.neighborSet a ≠ G.neighborSet b) :
    neighborhoodClassCount (replaceTwinClass G a b) < neighborhoodClassCount G := by
  unfold neighborhoodClassCount
  rw [neighborSets_replaceTwinClass G a b hab]
  exact Finset.card_image_le.trans_lt <|
    Finset.card_erase_lt_of_mem (Finset.mem_image_of_mem G.neighborSet (Finset.mem_univ b))

theorem exists_nonadj_neighborSet_ne_of_not_isCompleteMultipartite (G : SimpleGraph V)
    (hG : ¬ G.IsCompleteMultipartite) :
    ∃ a b : V, ¬ G.Adj a b ∧ G.neighborSet a ≠ G.neighborSet b := by
  obtain ⟨a, b, c, h⟩ := G.exists_isPathGraph3Compl_of_not_isCompleteMultipartite hG
  refine ⟨a, b, h.not_adj_fst, ?_⟩
  intro hab
  have hc : c ∈ G.neighborSet b := h.adj
  rw [← hab] at hc
  exact h.not_adj_snd hc

/-- Split independent configurations by whether they meet a set of vertices with the same
open neighborhood. The representative need not belong to that set. -/
theorem independenceEval_twinClass_split (G : SimpleGraph V) (A R : Finset V) (a : V)
    (hA : ∀ v ∈ A, G.neighborSet v = G.neighborSet a)
    (hdisj : Disjoint A R) (x : ℝ) :
    independenceEval G (A ∪ R) x =
      independenceEval G R x +
        ((1 + x) ^ A.card - 1) *
          independenceEval G (R.filter (fun v ↦ ¬ G.Adj a v)) x := by
  revert hA hdisj
  revert R
  refine Finset.induction_on A ?_ ?_
  · intro R _ _
    simp
  · intro v T hv ih R hT hdisj
    obtain ⟨hvR, hd⟩ := Finset.disjoint_insert_left.mp hdisj
    have hvN := hT v (Finset.mem_insert_self v T)
    have hTwins (u : V) (hu : u ∈ T) : G.neighborSet u = G.neighborSet a :=
      hT u (Finset.mem_insert_of_mem hu)
    let F := R.filter (fun u ↦ ¬ G.Adj a u)
    have hF : F ⊆ R := by
      dsimp [F]
      exact Finset.filter_subset _ _
    have hFF : F.filter (fun u ↦ ¬ G.Adj a u) = F := by
      apply Finset.filter_true_of_mem
      intro u hu
      exact (Finset.mem_filter.mp hu).2
    have hvTR : v ∉ T ∪ R := fun hm ↦ (Finset.mem_union.mp hm).elim hv hvR
    have herase : (insert v T ∪ R).erase v = T ∪ R := by
      rw [Finset.insert_union, Finset.erase_insert hvTR]
    have hclosed : IndependentPartitionDeletion.closedComplement G (insert v T ∪ R) v =
        T ∪ F := by
      unfold IndependentPartitionDeletion.closedComplement
      rw [herase, Finset.filter_union]
      have hkeep : T.filter (fun u ↦ ¬ G.Adj v u) = T := by
        apply Finset.filter_true_of_mem
        intro u hu
        exact not_adj_of_neighborSet_eq G (hvN.trans (hTwins u hu).symm)
      have hfilter : R.filter (fun u ↦ ¬ G.Adj v u) = F := by
        have hadj : G.Adj v = G.Adj a := hvN
        change R.filter (fun u ↦ ¬ G.Adj v u) = R.filter (fun u ↦ ¬ G.Adj a u)
        apply Finset.ext
        intro u
        simp only [Finset.mem_filter, hadj]
      rw [hkeep, hfilter]
    have hsplitR : independenceEval G (T ∪ R) x =
        independenceEval G R x + ((1 + x) ^ T.card - 1) * independenceEval G F x :=
      ih R hTwins hd
    have hsplitF := ih F hTwins (Finset.disjoint_of_subset_right hF hd)
    rw [hFF] at hsplitF
    have hdel : independenceEval G (insert v T ∪ R) x =
        independenceEval G ((insert v T ∪ R).erase v) x +
          x * independenceEval G (IndependentPartitionDeletion.closedComplement G
            (insert v T ∪ R) v) x :=
      IndependentPartitionDeletion.partition_delete G _ v
        (Finset.mem_union_left R (Finset.mem_insert_self v T)) (fun _ ↦ x)
    change independenceEval G (insert v T ∪ R) x =
      independenceEval G R x + ((1 + x) ^ (insert v T).card - 1) * independenceEval G F x
    rw [hdel, herase, hclosed, hsplitR, hsplitF, Finset.card_insert_of_notMem hv, pow_succ]
    ring

end IndependencePolynomialSymmetrization

namespace LocalTwinComparison

open IndependencePolynomialSymmetrization

/-- The scalar comparison is shared by both directions. The deficits `u` and `w`
are `1 - (1 + x)^|A|` and `1 - (1 + x)^|B|`. In the graph application `m` is
the larger of the two single-neighborhood evaluations. -/
theorem scalar_copy_le {p₀ pA pB pAB m u w : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hA : pA ≤ m) (hB : pB ≤ m) (hAB : m ≤ pAB) :
    p₀ - (u + w - u * w) * m ≤ p₀ - u * pA - w * pB + u * w * pAB := by
  apply sub_nonneg.mp
  calc
    _ = u * (m - pA) + w * (m - pB) + u * w * (pAB - m) := by ring
    _ ≥ 0 := add_nonneg
      (add_nonneg (mul_nonneg hu (sub_nonneg.mpr hA)) (mul_nonneg hw (sub_nonneg.mpr hB)))
      (mul_nonneg (mul_nonneg hu hw) (sub_nonneg.mpr hAB))

variable {V : Type*}

/-- The part of the open-neighborhood class of `a` in the evaluation domain. -/
noncomputable def twinClassIn (G : SimpleGraph V) (U : Finset V) (a : V) : Finset V :=
  U.filter (fun v => G.neighborSet v = G.neighborSet a)

/-- The vertices of the evaluation domain outside the two selected classes. -/
noncomputable def twinRemainder (G : SimpleGraph V) (U : Finset V) (a b : V) : Finset V :=
  U.filter (fun v => G.neighborSet v ≠ G.neighborSet a ∧ G.neighborSet v ≠ G.neighborSet b)

private theorem twinRemainder_comm (G : SimpleGraph V) (U : Finset V) (a b : V) :
    twinRemainder G U a b = twinRemainder G U b a := by
  ext v
  simp only [twinRemainder, Finset.mem_filter, and_comm]

/-- Keep the vertices of `R` outside the open neighborhood of `a`. -/
noncomputable def avoidNeighborhood (G : SimpleGraph V) (a : V) (R : Finset V) : Finset V :=
  R.filter (fun v => ¬ G.Adj a v)

private theorem avoidNeighborhood_subset (G : SimpleGraph V) (a : V) (R : Finset V) :
    avoidNeighborhood G a R ⊆ R :=
  Finset.filter_subset _ _

/-- The old evaluation uses two rounds of `independenceEval_twinClass_split`.
Split on `A`, then split on `B` in both resulting summands. Nonadjacency
keeps all of `B` in the second summand. The four terms correspond to
meeting neither class, only `A`, only `B`, or both. -/
private theorem eval_two_classes (G : SimpleGraph V) (a b : V) (A B R : Finset V)
    (hA : ∀ v ∈ A, G.neighborSet v = G.neighborSet a)
    (hB : ∀ v ∈ B, G.neighborSet v = G.neighborSet b)
    (hAB : Disjoint A B) (hAR : Disjoint A R) (hBR : Disjoint B R)
    (hab : ¬ G.Adj a b) (x : ℝ) :
    independenceEval G ((A ∪ B) ∪ R) x =
      independenceEval G R x +
        ((1 + x) ^ A.card - 1) * independenceEval G (avoidNeighborhood G a R) x +
        ((1 + x) ^ B.card - 1) * independenceEval G (avoidNeighborhood G b R) x +
        ((1 + x) ^ A.card - 1) * ((1 + x) ^ B.card - 1) *
          independenceEval G (avoidNeighborhood G a R ∩ avoidNeighborhood G b R) x := by
  have hKeep : B.filter (fun v => ¬ G.Adj a v) = B := by
    apply Finset.filter_true_of_mem
    intro v hv hav
    have hmem : a ∈ G.neighborSet v := hav.symm
    rw [hB v hv] at hmem
    exact hab (G.adj_symm hmem)
  have hFilter : avoidNeighborhood G a (B ∪ R) = B ∪ avoidNeighborhood G a R := by
    unfold avoidNeighborhood
    rw [Finset.filter_union, hKeep]
  have hBoth : avoidNeighborhood G b (avoidNeighborhood G a R) =
      avoidNeighborhood G a R ∩ avoidNeighborhood G b R := by
    ext v
    simp only [avoidNeighborhood, Finset.mem_filter, Finset.mem_inter]
    tauto
  have hSplitA : independenceEval G (A ∪ (B ∪ R)) x =
      independenceEval G (B ∪ R) x +
        ((1 + x) ^ A.card - 1) * independenceEval G (avoidNeighborhood G a (B ∪ R)) x :=
    independenceEval_twinClass_split G A (B ∪ R) a hA
      (Finset.disjoint_union_right.mpr ⟨hAB, hAR⟩) x
  have hSplitB : independenceEval G (B ∪ R) x =
      independenceEval G R x +
        ((1 + x) ^ B.card - 1) * independenceEval G (avoidNeighborhood G b R) x :=
    independenceEval_twinClass_split G B R b hB hBR x
  have hSplitB' : independenceEval G (B ∪ avoidNeighborhood G a R) x =
      independenceEval G (avoidNeighborhood G a R) x +
        ((1 + x) ^ B.card - 1) *
          independenceEval G (avoidNeighborhood G b (avoidNeighborhood G a R)) x :=
    independenceEval_twinClass_split G B (avoidNeighborhood G a R) b hB
      (Finset.disjoint_of_subset_right (avoidNeighborhood_subset G a R) hBR) x
  rw [Finset.union_assoc, hSplitA, hFilter, hSplitB, hSplitB', hBoth]
  ring

open D5.S3.Combinatorics.Graph.LinearForests.FiniteForestCatalan (partition_congr)

/-- In the replacement graph a single split on `A ∪ B` suffices.
The graph on the remainder and the source neighborhood there are preserved. -/
private theorem eval_merged_classes (G : SimpleGraph V) (a b : V) (A B R : Finset V)
    (hA : ∀ v ∈ A, G.neighborSet v = G.neighborSet a)
    (hB : ∀ v ∈ B, G.neighborSet v = G.neighborSet b)
    (hR : ∀ v ∈ R, G.neighborSet v ≠ G.neighborSet b)
    (hAB : Disjoint A B) (hAR : Disjoint A R) (hBR : Disjoint B R)
    (hab : ¬ G.Adj a b) (x : ℝ) :
    independenceEval (replaceTwinClass G a b) ((A ∪ B) ∪ R) x =
      independenceEval G R x +
        ((1 + x) ^ (A.card + B.card) - 1) * independenceEval G (avoidNeighborhood G a R) x := by
  let H := replaceTwinClass G a b
  have hTwins : ∀ v ∈ A ∪ B, H.neighborSet v = H.neighborSet a := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact replaceTwinClass_preserves_neighborSet_eq G a b (hA v hv)
    · exact (replaceTwinClass_preserves_neighborSet_eq G a b (hB v hv)).trans
        (replaceTwinClass_merges G a b).symm
  have hSource : H.neighborSet a = G.neighborSet a :=
    (neighborSet_replaceTwinClass_source_eq_iff G a b).mpr hab
  have hFilter : avoidNeighborhood H a R = avoidNeighborhood G a R := by
    ext v
    have hv : H.Adj a v ↔ G.Adj a v := by
      change v ∈ H.neighborSet a ↔ v ∈ G.neighborSet a
      rw [hSource]
    simp only [avoidNeighborhood, Finset.mem_filter, hv]
  have hEval (S : Finset V) (hS : S ⊆ R) : independenceEval H S x = independenceEval G S x := by
    unfold independenceEval
    exact partition_congr H G S
      (fun v hv w hw => replaceTwinClass_adj_outside G a b (hR v (hS hv)) (hR w (hS hw)))
      (fun _ => x)
  have hSplit : independenceEval H ((A ∪ B) ∪ R) x =
      independenceEval H R x +
        ((1 + x) ^ (A ∪ B).card - 1) * independenceEval H (avoidNeighborhood H a R) x :=
    independenceEval_twinClass_split H (A ∪ B) R a hTwins
      (Finset.disjoint_union_left.mpr ⟨hAR, hBR⟩) x
  change independenceEval H ((A ∪ B) ∪ R) x = _
  rw [hSplit, hFilter, hEval R (fun _ hv => hv), hEval _ (avoidNeighborhood_subset G a R),
    Finset.card_union_of_disjoint hAB]

/-- Replace the class of `b` by copies of `a` when avoiding `a` on the
remainder gives at least the evaluation obtained by avoiding `b`.
Let `p₀`, `pA`, `pB`, and `pAB` be the evaluations on the remainder with
neither neighborhood, only `a`'s, only `b`'s, or both neighborhoods deleted.
The old split supplies `p₀ - u*pA - w*pB + u*w*pAB`. The merged split
supplies `p₀ - (u+w-u*w)*pA`, since the new class has size `|A|+|B|`.
Moving the merged-class term to the old side gives the five-term sum
`p₀ - u*pA - w*pB + u*w*pAB + (u+w-u*w)*pA` to compare with `p₀`.
`scalar_copy_le` factors the difference after the common `p₀` cancels. -/
theorem eval_copy_a_le (G : SimpleGraph V) (U : Finset V) (a b : V)
    (hne : G.neighborSet a ≠ G.neighborSet b) (hab : ¬ G.Adj a b)
    {x : ℝ} (hx₁ : -1 ≤ x) (hx₀ : x ≤ 0)
    (hnonneg : ∀ S ⊆ U, 0 ≤ independenceEval G S x)
    (hChoice : independenceEval G (avoidNeighborhood G b (twinRemainder G U a b)) x ≤
      independenceEval G (avoidNeighborhood G a (twinRemainder G U a b)) x) :
    independenceEval (replaceTwinClass G a b) U x ≤ independenceEval G U x := by
  let A := twinClassIn G U a
  let B := twinClassIn G U b
  let R := twinRemainder G U a b
  let RA := avoidNeighborhood G a R
  let RB := avoidNeighborhood G b R
  have hA : ∀ v ∈ A, G.neighborSet v = G.neighborSet a := fun _ hv =>
    (Finset.mem_filter.mp hv).2
  have hB : ∀ v ∈ B, G.neighborSet v = G.neighborSet b := fun _ hv =>
    (Finset.mem_filter.mp hv).2
  have hR (v : V) (hv : v ∈ R) :
      v ∈ U ∧ G.neighborSet v ≠ G.neighborSet a ∧ G.neighborSet v ≠ G.neighborSet b :=
    Finset.mem_filter.mp hv
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB =>
    hne ((hA v hvA).symm.trans (hB v hvB))
  have hAR : Disjoint A R := Finset.disjoint_left.mpr fun v hvA hvR =>
    (hR v hvR).2.1 (hA v hvA)
  have hBR : Disjoint B R := Finset.disjoint_left.mpr fun v hvB hvR =>
    (hR v hvR).2.2 (hB v hvB)
  have hDomain : (A ∪ B) ∪ R = U := by
    ext v
    simp only [A, B, R, twinClassIn, twinRemainder, Finset.mem_union, Finset.mem_filter]
    tauto
  have hRASub : RA ⊆ U := (avoidNeighborhood_subset G a R).trans fun v hv => (hR v hv).1
  have hBoth : independenceEval G RA x ≤ independenceEval G (RA ∩ RB) x :=
    IndependencePolynomialRoots.independenceEval_le_of_subset G
      (fun _ hv => (Finset.mem_inter.mp hv).1) hx₀
      (fun S hS => hnonneg S (hS.trans hRASub))
  let u := 1 - (1 + x) ^ A.card
  let w := 1 - (1 + x) ^ B.card
  have ht₀ : 0 ≤ 1 + x := by linarith
  have ht₁ : 1 + x ≤ 1 := by linarith
  have hu : 0 ≤ u := sub_nonneg.mpr (pow_le_one₀ ht₀ ht₁)
  have hw : 0 ≤ w := sub_nonneg.mpr (pow_le_one₀ ht₀ ht₁)
  have hOld : independenceEval G U x =
      independenceEval G R x - u * independenceEval G RA x - w * independenceEval G RB x +
        u * w * independenceEval G (RA ∩ RB) x := by
    calc
      _ = independenceEval G ((A ∪ B) ∪ R) x := congrArg (fun S => independenceEval G S x) hDomain.symm
      _ = _ := by
        rw [eval_two_classes G a b A B R hA hB hAB hAR hBR hab x]
        dsimp only [u, w, RA, RB]
        ring
  have hNew : independenceEval (replaceTwinClass G a b) U x =
      independenceEval G R x - (u + w - u * w) * independenceEval G RA x := by
    calc
      _ = independenceEval (replaceTwinClass G a b) ((A ∪ B) ∪ R) x :=
        congrArg (fun S => independenceEval (replaceTwinClass G a b) S x) hDomain.symm
      _ = _ := by
        rw [eval_merged_classes G a b A B R hA hB (fun v hv => (hR v hv).2.2)
          hAB hAR hBR hab x, pow_add]
        dsimp only [u, w, RA]
        ring
  rw [hNew, hOld]
  exact scalar_copy_le hu hw le_rfl hChoice hBoth

/-- Replace the class of `a` by copies of `b` when avoiding `b` gives
the larger residual evaluation. -/
theorem eval_copy_b_le (G : SimpleGraph V) (U : Finset V) (a b : V)
    (hne : G.neighborSet a ≠ G.neighborSet b) (hab : ¬ G.Adj a b)
    {x : ℝ} (hx₁ : -1 ≤ x) (hx₀ : x ≤ 0)
    (hnonneg : ∀ S ⊆ U, 0 ≤ independenceEval G S x)
    (hChoice : independenceEval G (avoidNeighborhood G a (twinRemainder G U a b)) x ≤
      independenceEval G (avoidNeighborhood G b (twinRemainder G U a b)) x) :
    independenceEval (replaceTwinClass G b a) U x ≤ independenceEval G U x := by
  apply eval_copy_a_le G U b a hne.symm (fun h => hab h.symm) hx₁ hx₀ hnonneg
  rw [twinRemainder_comm G U b a]
  exact hChoice

/-- At the given activity, at least one of the two whole-class replacements
weakly decreases the independence evaluation on `U`. -/
theorem eval_copy_either_le (G : SimpleGraph V) (U : Finset V) (a b : V)
    (hne : G.neighborSet a ≠ G.neighborSet b) (hab : ¬ G.Adj a b)
    {x : ℝ} (hx₁ : -1 ≤ x) (hx₀ : x ≤ 0)
    (hnonneg : ∀ S ⊆ U, 0 ≤ independenceEval G S x) :
    independenceEval (replaceTwinClass G a b) U x ≤ independenceEval G U x ∨
      independenceEval (replaceTwinClass G b a) U x ≤ independenceEval G U x := by
  rcases le_total
    (independenceEval G (avoidNeighborhood G b (twinRemainder G U a b)) x)
    (independenceEval G (avoidNeighborhood G a (twinRemainder G U a b)) x) with h | h
  · exact Or.inl (eval_copy_a_le G U a b hne hab hx₁ hx₀ hnonneg h)
  · exact Or.inr (eval_copy_b_le G U a b hne hab hx₁ hx₀ hnonneg h)

end LocalTwinComparison

namespace UpperPointwise

open IndependencePolynomialSymmetrization

variable {V : Type*}

/-- When all induced domains of triangle-free graphs on the carrier have
nonnegative evaluation at the given activity, whole-class replacement descends to a
triangle-free complete multipartite graph on that same carrier. -/
theorem exists_completeMultipartite_eval_le [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0)
    (hnonneg : ∀ (H : SimpleGraph V), H.CliqueFree 3 →
      ∀ U : Finset V, 0 ≤ independenceEval H U x) :
    ∃ H : SimpleGraph V, H.CliqueFree 3 ∧ H.IsCompleteMultipartite ∧
      independenceEval H Finset.univ x ≤ independenceEval G Finset.univ x := by
  suffices descend : ∀ K : SimpleGraph V, K.CliqueFree 3 →
      ∃ H : SimpleGraph V, H.CliqueFree 3 ∧ H.IsCompleteMultipartite ∧
        independenceEval H Finset.univ x ≤ independenceEval K Finset.univ x from
    descend G hG
  intro K
  induction K using (measure (neighborhoodClassCount (V := V))).wf.induction with
  | h K ih =>
    intro hK
    by_cases hcomplete : K.IsCompleteMultipartite
    · exact ⟨K, hK, hcomplete, le_rfl⟩
    obtain ⟨a, b, hab, hne⟩ := exists_nonadj_neighborSet_ne_of_not_isCompleteMultipartite
      K hcomplete
    have descendCopy (u v : V) (hne' : K.neighborSet u ≠ K.neighborSet v)
        (hle : independenceEval (replaceTwinClass K u v) Finset.univ x ≤
          independenceEval K Finset.univ x) :
        ∃ H : SimpleGraph V, H.CliqueFree 3 ∧ H.IsCompleteMultipartite ∧
          independenceEval H Finset.univ x ≤ independenceEval K Finset.univ x := by
      obtain ⟨H, hH, hcompleteH, hleH⟩ := ih (replaceTwinClass K u v)
        (neighborhoodClassCount_replaceTwinClass_lt K u v hne')
        (cliqueFree_replaceTwinClass K u v hK)
      exact ⟨H, hH, hcompleteH, hleH.trans hle⟩
    rcases LocalTwinComparison.eval_copy_either_le K Finset.univ a b hne hab
      hx.1 hx.2 (fun U _ => hnonneg K hK U) with hle | hle
    · exact descendCopy a b hne hle
    · exact descendCopy b a hne.symm hle

/-- In the presence of an edge, the neighborhood of one endpoint and its
complement form the two nonempty parts. -/
theorem eq_bot_or_completeBipartite (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (hcomplete : G.IsCompleteMultipartite) :
    G = ⊥ ∨ ∃ s : Set V, s.Nonempty ∧ sᶜ.Nonempty ∧
      Nonempty (G ≃g completeBipartiteGraph s (sᶜ : Set V)) := by
  classical
  by_cases hedge : ∃ a b, G.Adj a b
  · obtain ⟨a, b, hab⟩ := hedge
    let s := G.neighborSet a
    have hInside {u v : V} (hu : u ∈ s) (hv : v ∈ s) : ¬ G.Adj u v := by
      intro huv
      exact hG {a, u, v} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hu, hv, huv⟩)
    have hOutside {u v : V} (hu : u ∈ sᶜ) (hv : v ∈ sᶜ) : ¬ G.Adj u v :=
      hcomplete.trans u a v (fun hua => hu hua.symm) hv
    have hAcross {u v : V} (hu : u ∈ s) (hv : v ∈ sᶜ) : G.Adj u v := by
      by_contra huv
      exact (hcomplete.trans a v u hv (fun hvu => huv hvu.symm)) hu
    refine Or.inr ⟨s, ⟨b, hab⟩, ⟨a, G.irrefl⟩, ?_⟩
    suffices Nonempty (completeBipartiteGraph s (sᶜ : Set V) ≃g G) from
      this.map (fun e => e.symm)
    refine ⟨{ Equiv.Set.sumCompl s with map_rel_iff' := ?_ }⟩
    intro u v
    rcases u with u | u <;> rcases v with v | v
    · simpa [completeBipartiteGraph_adj] using hInside u.property v.property
    · simpa [completeBipartiteGraph_adj] using hAcross u.property v.property
    · simpa [completeBipartiteGraph_adj] using (hAcross v.property u.property).symm
    · simpa [completeBipartiteGraph_adj] using hOutside u.property v.property
  · left
    ext u v
    exact iff_of_false (fun huv => hedge ⟨u, v, huv⟩) (by simp)

end UpperPointwise

section Balancing

set_option autoImplicit false

theorem balanced_powers {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : ℕ) :
    t ^ ((a + b) / 2) + t ^ ((a + b + 1) / 2) ≤ t ^ a + t ^ b := by
  have transfer {u v : ℕ} (hgap : v + 2 ≤ u) :
      t ^ (u - 1) + t ^ (v + 1) ≤ t ^ u + t ^ v := by
    have huv : v ≤ u - 1 := by omega
    have hmono : t ^ (u - 1) ≤ t ^ v :=
      pow_le_pow_of_le_one ht0 ht1 huv
    have hu : t ^ u = t ^ (u - 1) * t := by
      calc
        t ^ u = t ^ ((u - 1) + 1) :=
          congrArg (fun n : ℕ => t ^ n) (by omega)
        _ = _ := pow_succ t (u - 1)
    rw [hu, pow_succ t v]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hmono)]
  have aux : ∀ (v k : ℕ),
      t ^ ((v + k + v) / 2) + t ^ ((v + k + v + 1) / 2) ≤
        t ^ (v + k) + t ^ v := by
    intro v k
    induction k using Nat.twoStepInduction generalizing v with
    | zero =>
        have hLo : (v + 0 + v) / 2 = v := by omega
        have hHi : (v + 0 + v + 1) / 2 = v := by omega
        rw [hLo, hHi]
        simp
    | one =>
      have hLo : (v + 1 + v) / 2 = v := by omega
      have hHi : (v + 1 + v + 1) / 2 = v + 1 := by omega
      change t ^ ((v + 1 + v) / 2) + t ^ ((v + 1 + v + 1) / 2) ≤
        t ^ (v + 1) + t ^ v
      rw [hLo, hHi]
      simp [add_comm]
    | more k ih _ =>
      change t ^ ((v + k + 2 + v) / 2) +
        t ^ ((v + k + 2 + v + 1) / 2) ≤ t ^ (v + k + 2) + t ^ v
      have hLo : (v + k + 2 + v) / 2 =
          ((v + 1) + k + (v + 1)) / 2 := by omega
      have hHi : (v + k + 2 + v + 1) / 2 =
          ((v + 1) + k + (v + 1) + 1) / 2 := by omega
      have hInner : (v + 1) + k = (v + k + 2) - 1 := by omega
      have hi : t ^ (((v + 1) + k + (v + 1)) / 2) +
          t ^ (((v + 1) + k + (v + 1) + 1) / 2) ≤
            t ^ ((v + k + 2) - 1) + t ^ (v + 1) := by
        simpa only [← hInner] using ih (v + 1)
      have htr := transfer (u := v + k + 2) (v := v)
        (by omega)
      rw [hLo, hHi]
      exact hi.trans htr
  rcases le_total b a with hba | hab
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hba
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using aux b k
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, add_comm] using aux a k

end Balancing

namespace CompleteBipartiteEval

open Finset
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion
open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots (independenceEval)

variable {V A B : Type*}

private theorem sum_powerset_weight (U : Finset V) (x : ℝ) :
    (∑ S ∈ U.powerset, x ^ S.card) = (1 + x) ^ U.card := by
  simpa only [Finset.prod_const] using (Finset.prod_one_add (f := fun _ => x) U).symm

/-- The two side powersets cover the configurations and share only the empty set. -/
theorem independenceEval_completeBipartite [Fintype A] [Fintype B] (x : ℝ) :
    independenceEval (completeBipartiteGraph A B) univ x =
      (1 + x) ^ Fintype.card A + (1 + x) ^ Fintype.card B - 1 := by
  let L : Finset (A ⊕ B) := (univ : Finset A).map Function.Embedding.inl
  let R : Finset (A ⊕ B) := (univ : Finset B).map Function.Embedding.inr
  have hL (a : A) : Sum.inl a ∈ L := mem_map.mpr ⟨a, mem_univ a, rfl⟩
  have hR (b : B) : Sum.inr b ∈ R := mem_map.mpr ⟨b, mem_univ b, rfl⟩
  have hd : Disjoint L R := disjoint_map_inl_map_inr _ _
  have hconfig : configurations (completeBipartiteGraph A B) univ =
      L.powerset ∪ R.powerset := by
    ext S
    simp only [configurations, mem_filter, mem_powerset, subset_univ, true_and,
      mem_union, SimpleGraph.isIndepSet_iff]
    constructor
    · intro hS
      by_cases hleft : ∃ a : A, Sum.inl a ∈ S
      · obtain ⟨a, ha⟩ := hleft
        left
        intro v hv
        cases v with
        | inl b => exact hL b
        | inr b =>
          exact (hS ha hv (by simp) (by simp [completeBipartiteGraph_adj])).elim
      · right
        intro v hv
        cases v with
        | inl a => exact (hleft ⟨a, hv⟩).elim
        | inr b => exact hR b
    · rintro (hS | hS) u hu v hv _
      · obtain ⟨a, _, rfl⟩ := mem_map.mp (hS hu)
        obtain ⟨b, _, rfl⟩ := mem_map.mp (hS hv)
        simp [completeBipartiteGraph_adj]
      · obtain ⟨a, _, rfl⟩ := mem_map.mp (hS hu)
        obtain ⟨b, _, rfl⟩ := mem_map.mp (hS hv)
        simp [completeBipartiteGraph_adj]
  have hinter : L.powerset ∩ R.powerset = {∅} := by
    ext S
    simp only [mem_inter, mem_powerset, mem_singleton]
    exact ⟨fun ⟨hSL, hSR⟩ => disjoint_self.mp (hd.mono hSL hSR),
      fun h => h ▸ ⟨empty_subset _, empty_subset _⟩⟩
  have hsum := sum_union_inter (s₁ := L.powerset) (s₂ := R.powerset)
    (f := fun S => x ^ S.card)
  rw [hinter, sum_singleton, card_empty, pow_zero, sum_powerset_weight,
    sum_powerset_weight] at hsum
  simp only [independenceEval, partition, Finset.prod_const]
  have hcardL : L.card = Fintype.card A := by simp [L]
  have hcardR : R.card = Fintype.card B := by simp [R]
  rw [hcardL, hcardR] at hsum
  refine (sum_congr ?_ fun _ _ => rfl).trans (eq_sub_of_add_eq hsum)
  ext S
  simpa only [configurations, mem_filter] using Finset.ext_iff.mp hconfig S

private theorem independenceEval_bot [Fintype V] (x : ℝ) :
    independenceEval (⊥ : SimpleGraph V) univ x = (1 + x) ^ Fintype.card V := by
  simp only [independenceEval, partition, Finset.prod_const]
  rw [← card_univ, ← sum_powerset_weight]
  apply sum_congr _ (fun _ _ => rfl)
  ext S
  simp [configurations, SimpleGraph.isIndepSet_iff, Set.Pairwise]

private theorem independenceEval_iso [Fintype A] [Fintype B] {G : SimpleGraph A}
    {H : SimpleGraph B} (e : G ≃g H) (x : ℝ) :
    independenceEval G univ x = independenceEval H univ x := by
  have hindep (S : Finset A) :
      H.IsIndepSet ((S.map e.toEquiv.toEmbedding : Finset B) : Set B) ↔
        G.IsIndepSet (S : Set A) := by
    simp only [SimpleGraph.isIndepSet_iff]
    constructor
    · intro h u hu v hv hne huv
      exact h (mem_map.mpr ⟨u, hu, rfl⟩) (mem_map.mpr ⟨v, hv, rfl⟩)
        (fun heq => hne (e.injective heq)) (e.map_rel_iff.mpr huv)
    · intro h u hu v hv hne huv
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
      exact h ha hb (fun heq => hne (congrArg e heq)) (e.map_rel_iff.mp huv)
  change (∑ S ∈ configurations G univ, ∏ _v ∈ S, x) =
    ∑ S ∈ configurations H univ, ∏ _v ∈ S, x
  simp only [Finset.prod_const]
  refine sum_bij (fun S _ => S.map e.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    simpa only [configurations, mem_filter, mem_powerset, subset_univ, true_and, hindep]
      using hS
  · intro S _ T _ heq
    exact Finset.map_injective _ heq
  · intro T hT
    let S := T.map e.symm.toEquiv.toEmbedding
    have hmap : S.map e.toEquiv.toEmbedding = T := by
      have hinverse : e.symm.toEquiv.toEmbedding.trans e.toEquiv.toEmbedding =
          Function.Embedding.refl B := by
        ext v
        exact e.apply_symm_apply v
      simp [S, Finset.map_map, hinverse]
    refine ⟨S, ?_, hmap⟩
    simpa only [configurations, mem_filter, mem_powerset, subset_univ, true_and,
      ← hindep S, hmap] using hT
  · simp

/-- At activities where every induced evaluation of every triangle-free graph
on the carrier is nonnegative, the balanced complete bipartite evaluation is
a lower bound for the whole-carrier evaluation. -/
theorem balanced_eval_le [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0)
    (hnonneg : ∀ (H : SimpleGraph V), H.CliqueFree 3 →
      ∀ U : Finset V, 0 ≤ independenceEval H U x) :
    (1 + x) ^ (Fintype.card V / 2) + (1 + x) ^ ((Fintype.card V + 1) / 2) - 1 ≤
      independenceEval G univ x := by
  obtain ⟨H, hH, hcomplete, hle⟩ :=
    UpperPointwise.exists_completeMultipartite_eval_le G hG hx hnonneg
  refine le_trans ?_ hle
  have ht0 : 0 ≤ 1 + x := by linarith [hx.1]
  have ht1 : 1 + x ≤ 1 := by linarith [hx.2]
  rcases UpperPointwise.eq_bot_or_completeBipartite H hH hcomplete with rfl | ⟨s, _, _, ⟨e⟩⟩
  · rw [independenceEval_bot]
    simpa using sub_le_sub_right (balanced_powers ht0 ht1 (Fintype.card V) 0) (1 : ℝ)
  · rw [independenceEval_iso e, independenceEval_completeBipartite]
    have hcard : Fintype.card s + Fintype.card (sᶜ : Set V) = Fintype.card V :=
      Fintype.card_sum.symm.trans (Fintype.card_congr e.toEquiv.symm)
    simpa only [hcard] using sub_le_sub_right
      (balanced_powers ht0 ht1 (Fintype.card s) (Fintype.card (sᶜ : Set V))) (1 : ℝ)

end CompleteBipartiteEval

namespace BalancedRootEndpoint

/-- The evaluation for the two balanced part sizes, allowing an empty part. -/
def balancedEval (n : ℕ) (x : ℝ) : ℝ :=
  (1 + x) ^ (n / 2) + (1 + x) ^ ((n + 1) / 2) - 1

@[simp] theorem balancedEval_one (x : ℝ) : balancedEval 1 x = 1 + x := by
  norm_num [balancedEval]

theorem balancedEval_neg_one_eq_zero_iff {n : ℕ} (hn : 0 < n) :
    balancedEval n (-1) = 0 ↔ n = 1 := by
  constructor
  · intro h
    by_contra hne
    have ha : n / 2 ≠ 0 := by omega
    have hb : (n + 1) / 2 ≠ 0 := by omega
    norm_num [balancedEval, zero_pow ha, zero_pow hb] at h
  · rintro rfl
    rw [balancedEval_one]
    norm_num

private theorem endpoint_of_witness {ι : Type*} (s : Set ι) (p : ι → ℝ → ℝ)
    (b : ℝ → ℝ) {r : ℝ} (hr : r ≤ 0)
    (hwitness : ∃ i ∈ s, p i r = 0)
    (hbnonneg : 0 ≤ b r)
    (hbroot : ∀ x : ℝ, b x = 0 → x ≤ r)
    (hpointwise : ∀ i ∈ s, ∀ x ∈ Set.Icc r 0, b x ≤ p i x) :
    IsGreatest {x : ℝ | b x = 0} r ∧
      ∀ i ∈ s, ∀ x ∈ Set.Icc r 0, b x ≤ p i x := by
  obtain ⟨i, hi, hzero⟩ := hwitness
  have hle := hpointwise i hi r ⟨le_rfl, hr⟩
  exact ⟨⟨le_antisymm (hle.trans_eq hzero) hbnonneg, fun {x} hx => hbroot x hx⟩, hpointwise⟩

open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots (exists_common_root_bound independenceEval
  independenceEval_le_of_subset)

/-- Apply the common root theorem to every triangle-free graph and every induced
domain on the carrier. The balanced realization and the pointwise bound are
the inputs from the bipartite and symmetrization arguments. -/
theorem triangleFree_endpoint_of_pointwise {V : Type*} [Fintype V]
    (hV : 0 < Fintype.card V) (B : SimpleGraph V) (hB : B.CliqueFree 3)
    (hmodel : ∀ x : ℝ, independenceEval B Finset.univ x = balancedEval (Fintype.card V) x)
    (hpointwise : ∀ x ∈ Set.Icc (-1 : ℝ) 0,
      (∀ (G : SimpleGraph V), G.CliqueFree 3 →
        ∀ U : Finset V, 0 ≤ independenceEval G U x) →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
        balancedEval (Fintype.card V) x ≤ independenceEval G Finset.univ x) :
    ∃ r ∈ Set.Ico (-1 : ℝ) 0,
      IsGreatest {x : ℝ | balancedEval (Fintype.card V) x = 0} r ∧
      (r = -1 ↔ Fintype.card V = 1) ∧
      ∀ (G : SimpleGraph V), G.CliqueFree 3 → ∀ x ∈ Set.Icc r 0,
        balancedEval (Fintype.card V) x ≤ independenceEval G Finset.univ x := by
  let family := ((Finset.univ : Finset (SimpleGraph V)).filter
    (fun G => G.CliqueFree 3)).product (Finset.univ : Finset (Finset V))
  have hmem (G : SimpleGraph V) (U : Finset V) : (G, U) ∈ family ↔ G.CliqueFree 3 := by
    simp [family]
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hV
  obtain ⟨r, hr, hgreatest, _, hnonneg⟩ :=
    exists_common_root_bound family Prod.fst Prod.snd
      ⟨(B, {v}), (hmem B {v}).mpr hB, v, rfl⟩
  have hall (x : ℝ) (hx : x ∈ Set.Icc r 0) (G : SimpleGraph V) (hG : G.CliqueFree 3)
      (U : Finset V) : 0 ≤ independenceEval G U x :=
    hnonneg (G, U) ((hmem G U).mpr hG) x hx
  have hrat : r ∈ Set.Icc r 0 := ⟨le_rfl, hr.2.le⟩
  have hwitness : ∃ G : SimpleGraph V, G.CliqueFree 3 ∧
      independenceEval G Finset.univ r = 0 := by
    obtain ⟨⟨G, U⟩, hGU, hzero⟩ := hgreatest.1
    have hG := (hmem G U).mp hGU
    have hcompare := independenceEval_le_of_subset G (Finset.subset_univ U) hr.2.le
      (fun S _ => hall r hrat G hG S)
    exact ⟨G, hG, le_antisymm (hcompare.trans_eq hzero) (hall r hrat G hG _)⟩
  obtain ⟨hbroot, hle⟩ :=
    endpoint_of_witness {G : SimpleGraph V | G.CliqueFree 3}
      (fun G => independenceEval G Finset.univ) (balancedEval (Fintype.card V))
      hr.2.le hwitness (hmodel r ▸ hall r hrat B hB _)
      (fun x hx => hgreatest.2
        ⟨(B, Finset.univ), (hmem B Finset.univ).mpr hB, (hmodel x).trans hx⟩)
      (fun G hG x hx => hpointwise x ⟨hr.1.trans hx.1, hx.2⟩ (hall x hx) G hG)
  refine ⟨r, hr, hbroot, ?_, hle⟩
  constructor
  · intro heq
    exact (balancedEval_neg_one_eq_zero_iff hV).mp (heq ▸ hbroot.1)
  · intro heq
    have hroot := (balancedEval_neg_one_eq_zero_iff hV).mpr heq
    have hre := hbroot.1
    simp [heq] at hre
    linarith

end BalancedRootEndpoint

open BalancedRootEndpoint (balancedEval triangleFree_endpoint_of_pointwise)
open CompleteBipartiteEval (balanced_eval_le independenceEval_completeBipartite)
open D5.S3.StatisticalMechanics.HardCore.IndependentPartitionDeletion
open D5.S3.Combinatorics.Graph.Polynomials.IndependencePolynomialRoots (independenceEval)

/-- The balanced expression evaluates the complete bipartite graph with the two
balanced part sizes, including the case of an empty part. -/
theorem balancedCompleteBipartite_eval (n : ℕ) (x : ℝ) :
    independenceEval (completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2)))
      Finset.univ x = balancedEval n x := by
  simpa only [independenceEval,
    Fintype.card_fin, balancedEval] using
    (independenceEval_completeBipartite (A := Fin (n / 2)) (B := Fin ((n + 1) / 2)) x)

private theorem independenceEval_comap {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (H : SimpleGraph W) (x : ℝ) :
    independenceEval (H.comap e) Finset.univ x = independenceEval H Finset.univ x := by
  simp only [independenceEval, partition, Finset.prod_const]
  apply Finset.sum_equiv (Equiv.finsetCongr e)
  · intro S
    simp only [configurations, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and, Equiv.finsetCongr_apply, Finset.coe_map,
      SimpleGraph.isIndepSet_iff]
    change (S : Set V).Pairwise (Function.onFun (fun v w => ¬ H.Adj v w) e) ↔
      (e '' (S : Set V)).Pairwise (fun v w => ¬ H.Adj v w)
    exact (e.injective.injOn.pairwise_image).symm
  · intro S _
    simp [Equiv.finsetCongr_apply]

/-- The balanced complete bipartite graph bounds the independence evaluation
from below on the closed interval from its greatest real root to zero. -/
theorem beaton55_upper {V : Type*} [Fintype V] [Nonempty V] :
    let n := Fintype.card V
    let K := completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))
    ∃ r ∈ Set.Ico (-1 : ℝ) 0,
      IsGreatest {x : ℝ | independenceEval K Finset.univ x = 0} r ∧
      (r = -1 ↔ n = 1) ∧
      ∀ (G : SimpleGraph V), G.CliqueFree 3 → ∀ x ∈ Set.Icc r 0,
        independenceEval K Finset.univ x ≤ independenceEval G Finset.univ x := by
  dsimp only
  let n := Fintype.card V
  let A := Fin (n / 2)
  let B := Fin ((n + 1) / 2)
  let K := completeBipartiteGraph A B
  have hcard : Fintype.card (A ⊕ B) = n := by
    simp only [A, B, Fintype.card_sum, Fintype.card_fin]
    omega
  let e : V ≃ A ⊕ B := (Fintype.equivFin V).trans (Fintype.equivFinOfCardEq hcard).symm
  have hK : K.CliqueFree 3 :=
    (SimpleGraph.CompleteBipartiteGraph.bicoloring A B).colorable.cliqueFree (by decide)
  have hmodel (x : ℝ) :
      independenceEval (K.comap e) Finset.univ x = balancedEval n x :=
    (independenceEval_comap e K x).trans (balancedCompleteBipartite_eval n x)
  obtain ⟨r, hr, hroot, hsingle, hle⟩ :=
    triangleFree_endpoint_of_pointwise Fintype.card_pos (K.comap e)
      (hK.comap (SimpleGraph.Iso.comap e K).isContained) hmodel
      (fun _ hx hnonneg G hG => balanced_eval_le G hG hx hnonneg)
  simpa only [balancedCompleteBipartite_eval] using
    (show ∃ r ∈ Set.Ico (-1 : ℝ) 0,
      IsGreatest {x : ℝ | balancedEval n x = 0} r ∧
      (r = -1 ↔ n = 1) ∧
      ∀ (G : SimpleGraph V), G.CliqueFree 3 → ∀ x ∈ Set.Icc r 0,
        balancedEval n x ≤ independenceEval G Finset.univ x from
      ⟨r, hr, hroot, hsingle, hle⟩)

end D5.S3.Combinatorics.Graph.Polynomials.BeatonCameronUpper
