/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityVariableDegree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityVariableDegree
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact outer Kneser visibility on variable-degree fault intervals. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityVariableDegree.UpperBound
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Order.Interval.Finset.Fin

/-! Omega original.

For `4 ≤ d` and `6 * d + 24 < n`, the interval from
`d * n / 2 - 3 * d` inclusive to `(d + 1) * n / 2 - 3 * (d + 1)` exclusive
has an exact outer visibility maximum. This is an interval of Problem 1 of
Cicerone (arXiv:2612.20000v1).

The upper bound controls the degrees of the omission graph using active
triples. For attainment, use up to two cliques with a bounded-degree cyclic
graph on the remaining vertices, then trim to the required number of omissions.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.VariableDegree

open Finset DegreeTriple
open scoped BigOperators

open private
  internal_card_le_two_of_nonedge_aux
  touching_le_of_nonedge_aux
  maxDegree_le_touchCap_aux
  degree_add_degree_le_of_outside_closedNeighbors_aux
  twice_sum_degree_le_of_pair_cap_aux
  sum_degree_le_of_pair_cap_at_one_aux
  order_le_of_middle_excess_aux
  order_le_of_large_excess_aux
  maxDegree_le_of_activeTripleTouchCap_aux
  exists_common_nonneighbor_of_degree_ge_aux
  degree_add_degree_le_of_dense_touchCap_aux
  edgeCount_le_of_activeTripleTouchCap_zero_aux
  edgeCount_le_of_activeTripleTouchCap_one_aux
  edgeCount_le_of_activeTripleTouchCap_two_aux
  halfDegree_lt_commonNeighborCount_aux
  outerShortest_card_le_variableDegree_aux
  from D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityVariableDegree.UpperBound

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An active triple spans at most two edges. The cap counts edges touching it. -/
private def ActiveTripleTouchCap (c : ℕ) : Prop :=
  ∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 2 → (touching G T).card ≤ c

private theorem internal_card_le_two_of_nonedge {v x y : V}
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) (h : ¬G.Adj v y) :
    (internal G {v, x, y}).card ≤ 2 :=
  internal_card_le_two_of_nonedge_aux G hvx hvy hxy h

private theorem touching_le_of_nonedge {c : ℕ} (hcap : ActiveTripleTouchCap G c)
    {v x y : V} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) (h : ¬G.Adj v y) :
    (touching G {v, x, y}).card ≤ c :=
  touching_le_of_nonedge_aux G hcap hvx hvy hxy h

/-- In a noncomplete graph of order at least three, each vertex lies in an active triple. -/
private theorem maxDegree_le_touchCap {c : ℕ} (hn : 3 ≤ Fintype.card V)
    (hnotComplete : G ≠ ⊤) (hcap : ActiveTripleTouchCap G c) : G.maxDegree ≤ c :=
  maxDegree_le_touchCap_aux G hn hnotComplete hcap

/-- A pair outside the closed neighborhood has only its own possible internal edge
in the triple through the center. -/
private theorem degree_add_degree_le_of_outside_closedNeighbors {c : ℕ}
    (hcap : ActiveTripleTouchCap G c) {v x y : V}
    (hx : x ∉ closedNeighbors G v) (hy : y ∉ closedNeighbors G v) (hxy : x ≠ y) :
    G.degree v + (G.degree x + G.degree y) ≤ c + (if G.Adj x y then 1 else 0) :=
  degree_add_degree_le_of_outside_closedNeighbors_aux G hcap hx hy hxy

omit [DecidableEq V] in
/-- A pair bound with an allowance of one for adjacency controls the degree sum
on a set of at least three vertices. -/
private theorem twice_sum_degree_le_of_pair_cap (B : Finset V) {k : ℕ} (ht : 3 ≤ B.card)
    (hpair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      G.degree x + G.degree y ≤ k + (if G.Adj x y then 1 else 0)) :
    2 * (∑ x ∈ B, G.degree x) ≤ (B.card + 1) * k :=
  twice_sum_degree_le_of_pair_cap_aux G B ht hpair

omit [DecidableEq V] in
private theorem sum_degree_le_of_pair_cap_at_one (B : Finset V) {d : ℕ}
    (ht : 2 ≤ B.card) (hd : 1 ≤ d)
    (hpair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      G.degree x + G.degree y ≤ 2 * d - 1 + (if G.Adj x y then 1 else 0)) :
    (∑ x ∈ B, G.degree x) ≤ B.card * (d - 1) + (d + 1) :=
  sum_degree_le_of_pair_cap_at_one_aux G B ht hd hpair

private theorem order_le_of_middle_excess {n b d a r k S : ℕ}
    (ha : 2 ≤ a) (ha' : a ≤ d + 2) (hr : r ≤ 2) (hk : k + a = 2 * d)
    (hb : b ≤ d + a + 3)
    (htotal : d * n ≤ b * (d + a + r) + S)
    (hs : 2 * S ≤ (n - b + 1) * k) (hbn : b ≤ n) :
    n ≤ 6 * d + 24 :=
  order_le_of_middle_excess_aux ha ha' hr hk hb htotal hs hbn

private theorem order_le_of_large_excess {d r a : ℕ} {v : V} {B : Finset V}
    (hB : 2 ≤ B.card) (hout : ∀ y ∈ B, y ∉ closedNeighbors G v)
    (hd : 1 ≤ d) (ha : d + 2 < a) (hv : G.degree v = d + a + r)
    (hcap : ActiveTripleTouchCap G (3 * d + r))
    (hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    Fintype.card V ≤ a + r + 1 :=
  order_le_of_large_excess_aux G hB hout hd ha hv hcap hdense

/-- At average degree at least `d`, the active-triple cap `3*d+r` forces
maximum degree at most `d+r` for each `r ≤ 2` at order greater than `6*d+24`. -/
private theorem maxDegree_le_of_activeTripleTouchCap {d r : ℕ} (hd : 4 ≤ d) (hr : r ≤ 2)
    (hn : 6 * d + 24 < Fintype.card V) (hnotComplete : G ≠ ⊤)
    (hcap : ActiveTripleTouchCap G (3 * d + r))
    (hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card) : G.maxDegree ≤ d + r :=
  maxDegree_le_of_activeTripleTouchCap_aux G (by omega) hr hn hnotComplete hcap hdense

omit [DecidableEq V] in
/-- The density and the degree cap supply enough degree-at-least-`d` vertices
to find one outside any two closed neighborhoods. -/
private theorem exists_common_nonneighbor_of_degree_ge {d : ℕ} (hd : 1 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V)
    (hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card)
    (hdegree : ∀ v, G.degree v ≤ d + 2) (a b : V) :
    ∃ w, d ≤ G.degree w ∧ a ≠ w ∧ b ≠ w ∧ ¬G.Adj a w ∧ ¬G.Adj b w :=
  exists_common_nonneighbor_of_degree_ge_aux G hd hn hdense hdegree a b

/-- Extend a pair by a common nonneighbor of degree at least `d`. -/
private theorem degree_add_degree_le_of_dense_touchCap {c d : ℕ} (hd : 1 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V)
    (hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card)
    (hdegree : ∀ v, G.degree v ≤ d + 2) (hcap : ActiveTripleTouchCap G c)
    {a b : V} (hab : a ≠ b) :
    G.degree a + G.degree b + d ≤ c + (if G.Adj a b then 1 else 0) :=
  degree_add_degree_le_of_dense_touchCap_aux G hd hn hdense hdegree hcap hab

/-- The edge capacity upper bound at active-triple touch cap `3*d`. -/
private theorem edgeCount_le_of_activeTripleTouchCap_zero {d : ℕ} (hd : 4 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V) (hnotComplete : G ≠ ⊤)
    (hcap : ActiveTripleTouchCap G (3 * d)) :
    G.edgeFinset.card ≤ d * Fintype.card V / 2 :=
  edgeCount_le_of_activeTripleTouchCap_zero_aux G (by omega) hn hnotComplete hcap

/-- The edge capacity upper bound at active-triple touch cap `3*d+1`. -/
private theorem edgeCount_le_of_activeTripleTouchCap_one {d : ℕ} (hd : 4 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V) (hnotComplete : G ≠ ⊤)
    (hcap : ActiveTripleTouchCap G (3 * d + 1)) :
    G.edgeFinset.card ≤ (d * Fintype.card V + (d + 2)) / 2 :=
  edgeCount_le_of_activeTripleTouchCap_one_aux G (by omega) hn hnotComplete hcap

/-- The edge capacity upper bound at active-triple touch cap `3*d+2`. -/
private theorem edgeCount_le_of_activeTripleTouchCap_two {d : ℕ} (hd : 4 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V) (hnotComplete : G ≠ ⊤)
    (hcap : ActiveTripleTouchCap G (3 * d + 2)) :
    G.edgeFinset.card ≤ (d * Fintype.card V + 2 * (d + 2)) / 2 :=
  edgeCount_le_of_activeTripleTouchCap_two_aux G (by omega) hn hnotComplete hcap

end Graph

private theorem halfDegree_lt_commonNeighborCount {n d : ℕ} (hn : 6 * d + 24 < n) :
    (d + 1) * n / 2 < commonNeighborCount n :=
  halfDegree_lt_commonNeighborCount_aux hn

/-- The outer shortest-path upper bound on the fault interval for degree `d`.
The first branch whose omission count fits its capacity determines the bound. -/
private theorem outerShortest_card_le_variableDegree {n d k : ℕ} (hd : 4 ≤ d)
    (hn : 6 * d + 24 < n)
    (hlo : d * n / 2 - 3 * d ≤ k)
    (hhi : k < (d + 1) * n / 2 - 3 * (d + 1))
    {X : Finset (Edge n)} (hX : OuterShortest X k) :
    let m (i : ℕ) := k + 1 + 3 * d + i
    let b (i : ℕ) := (d * n + i * (d + 2)) / 2
    X.card ≤ n.choose 2 -
      (if m 1 ≤ b 1 then m 1 else if m 2 ≤ b 2 then m 2 else m 3) :=
  outerShortest_card_le_variableDegree_aux (by omega) hn hlo hhi hX

noncomputable section

/-- Join two cyclic indices by the undirected jumps of lengths 1 through `r`. -/
private def shortCyclicGraph (q r : ℕ) [NeZero q] : SimpleGraph (Fin q) :=
  SimpleGraph.circulantGraph {x : Fin q | 0 < x.val ∧ x.val ≤ r}

private theorem shortCyclicGraph_adj {q r : ℕ} [NeZero q] {x y : Fin q} :
    (shortCyclicGraph q r).Adj x y ↔
      (0 < (x - y).val ∧ (x - y).val ≤ r) ∨ (0 < (y - x).val ∧ (y - x).val ≤ r) := by
  rw [shortCyclicGraph, SimpleGraph.circulantGraph_adj]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  simp only [sub_self, Fin.val_zero, lt_irrefl, false_and, or_self] at h

open scoped Classical in
/-- Short jumps and their negatives give two disjoint sets of `r` neighbors. -/
private theorem shortCyclicGraph_degree_card {q r : ℕ} [NeZero q] (hr : 2 * r < q) :
    (∀ x, (shortCyclicGraph q r).degree x = 2 * r) ∧
      (shortCyclicGraph q r).edgeFinset.card = r * q := by
  let J : Finset (Fin q) := Ioc 0 ⟨r, by omega⟩
  let N := J.map (Equiv.neg (Fin q)).toEmbedding
  have hJ (z : Fin q) : z ∈ J ↔ 0 < z.val ∧ z.val ≤ r := by
    simp only [J, mem_Ioc, Fin.lt_def, Fin.le_def, Fin.val_zero]
  have hcard : J.card = r := by rw [Fin.card_Ioc, Fin.val_zero, Nat.sub_zero]
  have hdisj : Disjoint J N := by
    rw [Finset.disjoint_left]
    intro z hz hn
    obtain ⟨w, hw, heq⟩ := mem_map.mp hn
    change -w = z at heq
    have hwval := (hJ w).mp hw
    have hzval := (hJ z).mp hz
    have hw0 : w ≠ 0 := by
      intro h
      simpa [h] using hwval.1
    rw [← heq, Fin.val_neg, ite_eq_right hw0] at hzval
    omega
  have hdeg (x : Fin q) : (shortCyclicGraph q r).degree x = 2 * r := by
    have hcount : (J ∪ N).card = 2 * r := by
      rw [card_union_of_disjoint hdisj, card_map, hcard, two_mul]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcount]
    apply card_equiv (Equiv.subRight x)
    intro y
    rw [SimpleGraph.mem_neighborFinset, shortCyclicGraph_adj, Equiv.subRight_apply, mem_union,
      mem_map, hJ, ← hJ (x - y)]
    change x - y ∈ J ∨ _ ↔ _ ∨ ∃ w ∈ J, -w = y - x
    constructor
    · rintro (h | h)
      · exact Or.inr ⟨x - y, h, neg_sub _ _⟩
      · exact Or.inl h
    · rintro (h | ⟨w, hw, heq⟩)
      · exact Or.inr h
      · have hw' : w = x - y := by
          rw [← neg_sub y x, ← heq, neg_neg]
        exact Or.inl (hw' ▸ hw)
  refine ⟨hdeg, ?_⟩
  have hs := (shortCyclicGraph q r).sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  rwa [mul_left_comm, Nat.mul_comm q r, Nat.mul_left_cancel_iff (by decide : 0 < 2), eq_comm] at hs

open scoped Classical in
/-- The matching saturates the first twice `q / 2` vertices. -/
private theorem offsetMatching_half_degree (q : ℕ) (x : Fin q) :
    (offsetMatching q (q / 2)).degree x = if x.val < 2 * (q / 2) then 1 else 0 := by
  by_cases hx : x.val < 2 * (q / 2)
  · rw [ite_eq_left hx]
    apply Nat.le_antisymm
    · simpa only [← SimpleGraph.ncard_neighborSet] using offsetMatching_degree_le q (q / 2) x
    · apply ((offsetMatching q (q / 2)).degree_pos_iff_exists_adj x).mpr
      by_cases hl : x.val < q / 2
      · exact ⟨⟨x.val + q / 2, by omega⟩, Or.inl ⟨hl, rfl⟩⟩
      · exact ⟨⟨x.val - q / 2, by omega⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩
  · rw [ite_eq_right hx, SimpleGraph.degree_eq_zero]
    intro y hy
    change (_ ∧ _) ∨ (_ ∧ _) at hy
    omega

/-- The diameter edges are outside the short-jump circulant. -/
private theorem shortCyclicGraph_disjoint_offsetMatching {q r : ℕ} [NeZero q] (hr : r < q / 2) :
    Disjoint (shortCyclicGraph q r) (offsetMatching q (q / 2)) := by
  have hno {x y : Fin q} (hy : y.val = x.val + q / 2) :
      ¬(shortCyclicGraph q r).Adj x y := by
    have hxy : x ≤ y := by change x.val ≤ y.val; omega
    have hmod : (q - y.val + x.val) % q = q - y.val + x.val :=
      Nat.mod_eq_of_lt (by have := y.isLt; omega)
    rw [shortCyclicGraph_adj, Fin.val_sub x y, hmod, Fin.sub_val_of_le hxy]
    have := y.isLt
    omega
  rw [SimpleGraph.disjoint_left]
  intro x y hC hM
  change (_ ∧ _) ∨ (_ ∧ _) at hM
  rcases hM with ⟨_, hy⟩ | ⟨_, hx⟩
  · exact hno hy hC
  · exact hno hx hC.symm

/-- The short cyclic jumps, with a diameter matching at odd degree. -/
private def residualGraph (q d : ℕ) (h : d + 1 ≤ q) : SimpleGraph (Fin q) :=
  letI : NeZero q := ⟨by omega⟩
  if d % 2 = 0 then shortCyclicGraph q (d / 2)
  else shortCyclicGraph q (d / 2) ⊔ offsetMatching q (q / 2)

open scoped Classical in
/-- For every feasible order and degree, the witness attains the degree-sum bound. -/
private theorem residualGraph_card_degree {q d : ℕ} (h : d + 1 ≤ q) :
    (residualGraph q d h).edgeFinset.card = d * q / 2 ∧
      ∀ x, (residualGraph q d h).degree x ≤ d := by
  let : NeZero q := ⟨by omega⟩
  obtain ⟨hdeg, hcard⟩ := shortCyclicGraph_degree_card (q := q) (r := d / 2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · have hmul : d * q = 2 * (d / 2 * q) := by
      conv_lhs => rw [show d = 2 * (d / 2) by omega]
      rw [Nat.mul_assoc]
    rw [residualGraph, ite_eq_left hd, hcard, hmul, Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨rfl, fun x => (hdeg x).le.trans (by omega)⟩
  · have hmul : d * q = 2 * (d / 2 * q) + q := by
      conv_lhs => rw [show d = 2 * (d / 2) + 1 by omega]
      rw [Nat.add_mul, Nat.mul_assoc, one_mul]
    have hdisj := shortCyclicGraph_disjoint_offsetMatching (q := q) (r := d / 2) (by omega)
    rw [residualGraph, ite_eq_right (by omega : d % 2 ≠ 0)]
    refine ⟨?_, ?_⟩
    · have hc : (shortCyclicGraph q (d / 2)).edgeSet.ncard = d / 2 * q := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hcard]
      have hm : (offsetMatching q (q / 2)).edgeSet.ncard = q / 2 := by
        simpa only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] using
          (offsetMatching_card (n := q) (m := q / 2) (by omega))
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_sup,
        Set.ncard_union_eq (SimpleGraph.disjoint_edgeSet.mpr hdisj), hc, hm, hmul,
        Nat.mul_add_div (by decide : 2 > 0)]
    · intro x
      have hbound := degree_sup_le (shortCyclicGraph q (d / 2)) (offsetMatching q (q / 2)) x
      have hmatch := offsetMatching_half_degree q x
      simp only [← SimpleGraph.ncard_neighborSet] at hbound hdeg hmatch ⊢
      apply hbound.trans
      rw [hdeg, hmatch]
      split <;> omega

/-- A bound on incident edges for every triple of vertices. -/
private def AllTripleTouchCap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) : Prop :=
  ∀ T : Finset V, T.card = 3 → (touching G T).card ≤ c

open scoped Classical in
private theorem touching_mono {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} (hGH : G ≤ H) (T : Finset V) :
    touching G T ⊆ touching H T := by
  intro z hz
  obtain ⟨v, hv, hzv⟩ := mem_biUnion.mp hz
  have he := G.mem_incidenceFinset.mp hzv
  exact mem_biUnion.mpr ⟨v, hv, H.mem_incidenceFinset.mpr
    ⟨SimpleGraph.edgeSet_mono hGH he.1, he.2⟩⟩

open scoped Classical in
/-- An all-triple cap survives trimming the omission graph to the required size. -/
private theorem outerShortest_attains_of_allTripleTouchCap {n k c : ℕ}
    (hbudget : k + 1 ≤ commonNeighborCount n) (G : SimpleGraph (Fin n))
    (hsize : k + 1 + c ≤ G.edgeFinset.card) (hcap : AllTripleTouchCap G c) :
    ∃ X : Finset (Edge n), X.card = n.choose 2 - (k + 1 + c) ∧ OuterShortest X k := by
  let Z := graphOmissions G
  have hZ : Z.card = G.edgeFinset.card := graphOmissions_card G
  obtain ⟨Y, hYZ, hY⟩ := exists_subset_card_eq (show k + 1 + c ≤ Z.card by omega)
  have hsub : omittedGraph Y ≤ G := by
    rw [← graphOmissions_roundtrip G]
    exact omittedGraph_mono hYZ
  have hF : OmissionFeasible Y 1 k := (omissionFeasible_iff_touching Y).mpr (by
    intro T hT _
    have htouch := (card_le_card (touching_mono hsub T)).trans (hcap T hT)
    omega)
  have hb := Nat.add_sub_of_le hbudget
  refine ⟨univ \ Y, ?_, (outer_shortest_bridge _ hb).mpr
    ((tripleFeasible_compl_of_budget hb Y).mpr hF)⟩
  rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hY]

private def cliqueBlocks (r d : ℕ) : SimpleGraph (Fin r × Fin (d + 2)) :=
  (⊥ : SimpleGraph (Fin r)).boxProd (SimpleGraph.completeGraph (Fin (d + 2)))

open scoped Classical in
private theorem cliqueBlocks_degree (r d : ℕ) (x : Fin r × Fin (d + 2)) :
    (cliqueBlocks r d).degree x = d + 1 := by
  rw [cliqueBlocks, SimpleGraph.degree_boxProd]
  simp

private abbrev cliqueResidualSum {r n d : ℕ} (h : r * (d + 2) + d + 1 ≤ n) :
    SimpleGraph ((Fin r × Fin (d + 2)) ⊕ Fin (n - r * (d + 2))) :=
  (cliqueBlocks r d).sum (residualGraph (n - r * (d + 2)) d (by omega))

private def cliqueResidualEquiv {r n d : ℕ} (h : r * (d + 2) + d + 1 ≤ n) :
    (Fin r × Fin (d + 2)) ⊕ Fin (n - r * (d + 2)) ≃ Fin n :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega)

/-- A disjoint union of `r` cliques of order `d + 2` and a residual witness. -/
private def cliqueResidualGraph {r n d : ℕ} (h : r * (d + 2) + d + 1 ≤ n) :
    SimpleGraph (Fin n) :=
  (cliqueResidualSum h).map (cliqueResidualEquiv h).toEmbedding

private def cliqueResidualIso {r n d : ℕ} (h : r * (d + 2) + d + 1 ≤ n) :
    cliqueResidualSum h ≃g cliqueResidualGraph h :=
  SimpleGraph.Iso.map (cliqueResidualEquiv h) _

open scoped Classical in
/-- Up to two clique blocks give the stated capacity and bound all triple incidences. -/
private theorem cliqueResidualGraph_card_touchCap {r n d : ℕ}
    (hr : r ≤ 2) (h : r * (d + 2) + d + 1 ≤ n) :
    (cliqueResidualGraph h).edgeFinset.card = (d * n + r * (d + 2)) / 2 ∧
      AllTripleTouchCap (cliqueResidualGraph h) (3 * d + r) := by
  let q := n - r * (d + 2)
  let R := residualGraph q d (by dsimp [q]; omega)
  let G := cliqueResidualGraph h
  let e := cliqueResidualIso h
  obtain ⟨hcard, hdegree⟩ := residualGraph_card_degree (h := (by dsimp [q]; omega : d + 1 ≤ q))
  change R.edgeFinset.card = _ at hcard
  change ∀ v, R.degree v ≤ d at hdegree
  change G.edgeFinset.card = _ ∧ AllTripleTouchCap G _
  constructor
  · have hclique := (cliqueBlocks r d).sum_degrees_eq_twice_card_edges
    simp only [cliqueBlocks_degree, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul] at hclique
    have hsum :
        ((cliqueBlocks r d).sum R).edgeFinset.card =
          (cliqueBlocks r d).edgeFinset.card + R.edgeFinset.card := by
      simpa only [Fintype.card_sum, SimpleGraph.card_edgeSet] using
        Fintype.card_congr (SimpleGraph.edgeSetSumEquiv (G := cliqueBlocks r d) (H := R))
    have hn : q + r * (d + 2) = n := by dsimp [q]; omega
    have htotal : d * n + r * (d + 2) = d * q + r * (d + 2) * (d + 1) := by
      rw [← hn]
      ring
    rw [← e.card_edgeFinset_eq]
    change ((cliqueBlocks r d).sum R).edgeFinset.card = _
    rw [hsum, hcard, htotal, hclique, Nat.add_mul_div_left _ _ (by decide : 0 < 2), add_comm]
  intro T hT
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain ⟨c, rfl⟩ := e.surjective c
  have ht := touching_add_internal G hab hac hbc
  have hi := internal_triple_card G hab hac hbc
  have hbound (v : (Fin r × Fin (d + 2)) ⊕ Fin q) :
      G.degree (e v) ≤ v.elim (fun _ => d + 1) (fun _ => d) := by
    rw [e.degree_eq, ← SimpleGraph.ncard_neighborSet]
    cases v with
    | inl v =>
      change (((cliqueBlocks r d).sum R).neighborSet (.inl v)).ncard ≤ d + 1
      rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
        SimpleGraph.ncard_neighborSet, cliqueBlocks_degree]
    | inr v =>
      change (((cliqueBlocks r d).sum R).neighborSet (.inr v)).ncard ≤ d
      rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
        SimpleGraph.ncard_neighborSet]
      exact hdegree v
  have hpos (v : (Fin r × Fin (d + 2)) ⊕ Fin q) : v.elim (fun _ => 0 < r) (fun _ => True) := by
    cases v with
    | inl x => exact Nat.zero_lt_of_lt x.1.isLt
    | inr _ => trivial
  have ha := hbound a
  have hb := hbound b
  have hc := hbound c
  have hra := hpos a
  have hrb := hpos b
  have hrc := hpos c
  have hadj {x y : Fin r × Fin (d + 2)} (hne : e (.inl x) ≠ e (.inl y))
      (hblock : x.1 = y.1) : G.Adj (e (.inl x)) (e (.inl y)) := by
    have hs : x.2 ≠ y.2 := fun he => hne (congrArg (fun z => e (.inl z)) (Prod.ext hblock he))
    apply e.map_rel_iff.mpr
    change ((cliqueBlocks r d).sum R).Adj (.inl x) (.inl y)
    simp [cliqueBlocks, SimpleGraph.boxProd_adj, hblock, hs]
  have hsame (x y : Fin r) (hr₁ : r ≤ 1) : x = y := by
    have hx := x.isLt
    have hy := y.isLt
    exact Fin.ext (by omega)
  have hpigeon (x y z : Fin r) : x = y ∨ x = z ∨ y = z := by
    by_contra! hne
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    have hxy : x.val ≠ y.val := fun he => hne.1 (Fin.ext he)
    have hxz : x.val ≠ z.val := fun he => hne.2.1 (Fin.ext he)
    have hyz : y.val ≠ z.val := fun he => hne.2.2 (Fin.ext he)
    omega
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  all_goals simp only [Sum.elim_inl, Sum.elim_inr] at ha hb hc hra hrb hrc
  all_goals try omega
  · by_cases hr₁ : r ≤ 1
    · rw [ite_eq_left (hadj hab (hsame _ _ hr₁)),
        ite_eq_left (hadj hac (hsame _ _ hr₁)),
        ite_eq_left (hadj hbc (hsame _ _ hr₁))] at hi
      omega
    · rcases hpigeon a.1 b.1 c.1 with he | he | he
      · rw [ite_eq_left (hadj hab he)] at hi
        omega
      · rw [ite_eq_left (hadj hac he)] at hi
        omega
      · rw [ite_eq_left (hadj hbc he)] at hi
        omega
  · by_cases hr₁ : r ≤ 1
    · rw [ite_eq_left (hadj hab (hsame _ _ hr₁))] at hi
      omega
    · omega
  · by_cases hr₁ : r ≤ 1
    · rw [ite_eq_left (hadj hac (hsame _ _ hr₁))] at hi
      omega
    · omega
  · by_cases hr₁ : r ≤ 1
    · rw [ite_eq_left (hadj hbc (hsame _ _ hr₁))] at hi
      omega
    · omega

open scoped Classical in
private theorem allTripleTouchCap_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {d : ℕ} (hd : ∀ v, G.degree v ≤ d) :
    AllTripleTouchCap G (3 * d) := by
  intro T hT
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
  have ht := touching_add_internal G hab hac hbc
  have ha := hd a
  have hb := hd b
  have hc := hd c
  omega

/-- Each branch of the variable-degree bound is attained in the original outer predicate. -/
private theorem outerShortest_attains_variableDegree {n d k : ℕ}
    (hn : 6 * d + 24 < n) (hhi : k < (d + 1) * n / 2 - 3 * (d + 1)) :
    let m (i : ℕ) := k + 1 + 3 * d + i
    let b (i : ℕ) := (d * n + i * (d + 2)) / 2
    ∃ X : Finset (Edge n),
      X.card = n.choose 2 - (if m 1 ≤ b 1 then m 1 else if m 2 ≤ b 2 then m 2 else m 3) ∧
        OuterShortest X k := by
  classical
  let m (i : ℕ) := k + 1 + 3 * d + i
  let b (i : ℕ) := (d * n + i * (d + 2)) / 2
  change ∃ X : Finset (Edge n),
    X.card = n.choose 2 - (if m 1 ≤ b 1 then m 1 else if m 2 ≤ b 2 then m 2 else m 3) ∧
      OuterShortest X k
  have hroom : m 3 ≤ (d + 1) * n / 2 := by dsimp [m]; omega
  have hcommon := halfDegree_lt_commonNeighborCount hn
  have hbudget : k + 1 ≤ commonNeighborCount n := by dsimp [m] at hroom; omega
  have hclique (r : ℕ) (hr : r ≤ 2) (hfit : r * (d + 2) + d + 1 ≤ n) (hroom : m r ≤ b r) :
      ∃ X : Finset (Edge n), X.card = n.choose 2 - m r ∧ OuterShortest X k := by
    obtain ⟨hcount, hcap⟩ := cliqueResidualGraph_card_touchCap hr hfit
    have hsize : k + 1 + (3 * d + r) ≤ (cliqueResidualGraph hfit).edgeFinset.card := by
      simpa only [hcount, b, m, Nat.add_assoc] using hroom
    simpa only [m, Nat.add_assoc] using
      outerShortest_attains_of_allTripleTouchCap hbudget (cliqueResidualGraph hfit) hsize hcap
  by_cases hfirst : m 1 ≤ b 1
  · rw [ite_eq_left hfirst]
    exact hclique 1 (by decide) (by omega) hfirst
  rw [ite_eq_right hfirst]
  by_cases hsecond : m 2 ≤ b 2
  · rw [ite_eq_left hsecond]
    exact hclique 2 (by decide) (by omega) hsecond
  · rw [ite_eq_right hsecond]
    let hfit : (d + 1) + 1 ≤ n := by omega
    obtain ⟨hcount, hdeg⟩ := residualGraph_card_degree hfit
    have hcap := allTripleTouchCap_of_degree_le _ hdeg
    rw [show 3 * (d + 1) = 3 * d + 3 by omega] at hcap
    exact outerShortest_attains_of_allTripleTouchCap hbudget (residualGraph n (d + 1) hfit)
      (by simpa only [hcount, m, Nat.add_assoc] using hroom) hcap

/-- The exact greatest cardinality on the variable-degree fault interval. -/
theorem outerShortest_variableDegree_exact {n d k : ℕ} (hd : 4 ≤ d)
    (hn : 6 * d + 24 < n)
    (hlo : d * n / 2 - 3 * d ≤ k)
    (hhi : k < (d + 1) * n / 2 - 3 * (d + 1)) :
    let m (i : ℕ) := k + 1 + 3 * d + i
    let b (i : ℕ) := (d * n + i * (d + 2)) / 2
    IsGreatest {s : ℕ | ∃ X : Finset (Edge n), X.card = s ∧ OuterShortest X k}
      (n.choose 2 - (if m 1 ≤ b 1 then m 1 else if m 2 ≤ b 2 then m 2 else m 3)) :=
  ⟨outerShortest_attains_variableDegree hn hhi, by
    rintro _ ⟨X, rfl, hX⟩
    exact outerShortest_card_le_variableDegree hd hn hlo hhi hX⟩

end

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.VariableDegree
