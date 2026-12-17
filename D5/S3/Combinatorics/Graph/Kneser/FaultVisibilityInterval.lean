/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityInterval
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityInterval
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact mutual and outer Kneser visibility on the subcubic interval. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySix

/-! Omega original.

For `60 ≤ k`, `61 ≤ n`, `n ≤ k + 3` and `k + 10 ≤ (3 * n) / 2`, the mutual and
outer shortest-path visibility maxima in `K(n, 2)` are `n.choose 2 - k - 7` and
`n.choose 2 - k - 10`, respectively. This interval is part of Problem 1 in
Cicerone, arXiv:2612.20000v1.

Omitted pairs form a graph on the ground set. An active ground triple must leave
at least `k + 1` omitted edges disjoint from it. For outer attainment, take
`k + 10` edges of a cycle and the matching of offset `n / 2`. For mutual
attainment, take a full star and a matching of `k + 8 - n` edges on the leaves.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

open Finset DegreeTriple
open scoped BigOperators

noncomputable section

private theorem interval_choose_budget {k n : ℕ} (hn : 61 ≤ n)
    (hkn : k + 10 ≤ (3 * n) / 2) : k + 10 ≤ (n - 3).choose 2 := by
  rw [show n - 3 = (n - 4) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
    show n - 4 = (n - 5) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
  omega

private theorem interval_budget {k n : ℕ} (hn : 61 ≤ n)
    (hkn : k + 10 ≤ (3 * n) / 2) :
    k + 1 + (commonNeighborCount n - (k + 1)) = commonNeighborCount n := by
  rw [commonNeighborCount]
  have h := interval_choose_budget hn hkn
  omega

open scoped Classical in
private theorem omissionFeasible_iff_touching {n t k : ℕ} (Y : Finset (Edge n)) :
    OmissionFeasible Y t k ↔
      ∀ T : Finset (Fin n), T.card = 3 →
        t + (internal (omittedGraph Y) T).card ≤ 3 →
        (touching (omittedGraph Y) T).card + (k + 1) ≤ Y.card := by
  constructor
  · intro h T hT hactive
    rw [omitted_internal] at hactive
    have := h T hT hactive
    have := touching_count Y T
    omega
  · intro h T hT hactive
    change t + (Y ∩ pairs T).card ≤ 3 at hactive
    rw [← omitted_internal] at hactive
    have := h T hT hactive
    have := touching_count Y T
    omega

private theorem outer_interval_omissions_forbidden (k n : ℕ) (hk : 60 ≤ k)
    (hn : 61 ≤ n) (hnk : n ≤ k + 3) (hkn : k + 10 ≤ (3 * n) / 2)
    (Y : Finset (Edge n)) (hcard : Y.card = k + 9) : ¬ OmissionFeasible Y 1 k := by
  classical
  intro hY
  have hc := interval_choose_budget hn hkn
  have hchoose : Y.card < (n - 1).choose 2 := by
    have h := hc.trans (Nat.choose_le_choose 2 (show n - 3 ≤ n - 1 by omega))
    omega
  let G := omittedGraph Y
  have triple_bound {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hnac : ¬G.Adj a c) (hnbc : ¬G.Adj b c) :
      G.degree a + G.degree b + G.degree c ≤ 8 + (if G.Adj a b then 1 else 0) := by
    have hT : ({a, b, c} : Finset (Fin n)).card = 3 := by simp [hab, hac, hbc]
    have hi := internal_triple_card G hab hac hbc
    simp only [ite_eq_right hnac, ite_eq_right hnbc, Nat.add_zero] at hi
    have ht := touching_add_internal G hab hac hbc
    have h := (omissionFeasible_iff_touching Y).mp hY _ hT (by
      change 1 + (internal G {a, b, c}).card ≤ 3
      rw [hi]
      split_ifs <;> decide)
    change (touching G {a, b, c}).card + (k + 1) ≤ Y.card at h
    omega
  have hd8 (v : Fin n) : G.degree v ≤ 8 := by
    have h := incident_bound Y hY (meets_active_outer_next Y hchoose) v
    rw [← omitted_degree] at h
    change G.degree v + (k + 1) ≤ Y.card at h
    omega
  let S : Finset (Fin n) := {v | 1 < G.degree v}
  have hS11 : 11 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 1) G hd8
    rw [Fintype.card_fin] at h
    change 2 * G.edgeFinset.card ≤ n * 1 + (8 - 1) * S.card at h
    rw [omitted_card Y, hcard] at h
    omega
  have hd6 (a : Fin n) : G.degree a ≤ 6 := by
    obtain ⟨b, hb, hout⟩ := exists_mem_notMem_of_card_lt_card
      (show (closedNeighbors G a).card < S.card by
        rw [card_closedNeighbors]
        have := hd8 a
        omega)
    obtain ⟨hab, hnab⟩ := outside_closedNeighbors G hout
    obtain ⟨c, _, hac, hbc, hnac, hnbc⟩ :=
      exists_outside_neighborhoods G univ a b (by
        rw [card_univ, Fintype.card_fin]
        have := hd8 a
        have := hd8 b
        omega)
    have h := triple_bound hab hac hbc hnac hnbc
    rw [ite_eq_right hnab] at h
    have hdb := (mem_filter.mp hb).2
    omega
  have hS15 : 15 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 1) G hd6
    rw [Fintype.card_fin] at h
    change 2 * G.edgeFinset.card ≤ n * 1 + (6 - 1) * S.card at h
    rw [omitted_card Y, hcard] at h
    omega
  have hd4 (a : Fin n) : G.degree a ≤ 4 := by
    obtain ⟨b, hb, hab, _, hnab, _⟩ :=
      exists_outside_neighborhoods G S a a (by have := hd6 a; omega)
    obtain ⟨c, hc, hac, hbc, hnac, hnbc⟩ :=
      exists_outside_neighborhoods G S a b (by have := hd6 a; have := hd6 b; omega)
    have h := triple_bound hab hac hbc hnac hnbc
    rw [ite_eq_right hnab] at h
    have hdb := (mem_filter.mp hb).2
    have hdc := (mem_filter.mp hc).2
    omega
  have hE : G.edgeFinset.card = k + 9 := (omitted_card Y).trans hcard
  let A : Finset (Fin n) := {v | 2 < G.degree v}
  -- A degree-four vertex constrains all vertices of degree at least three.
  by_cases h3 : ∀ v, G.degree v ≤ 3
  · have hA : 12 ≤ A.card := by
      have h := degree_sum_le_of_degree_le (low := 2) G h3
      rw [Fintype.card_fin, hE] at h
      change 2 * (k + 9) ≤ n * 2 + (3 - 2) * A.card at h
      omega
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨b, hb, hab, _, hnab, _⟩ :=
      exists_outside_neighborhoods G A a a (by have := h3 a; omega)
    obtain ⟨c, hc, hac, hbc, hnac, hnbc⟩ :=
      exists_outside_neighborhoods G A a b (by have := h3 a; have := h3 b; omega)
    have hbnd := triple_bound hab hac hbc hnac hnbc
    rw [ite_eq_right hnab] at hbnd
    have hda : 2 < G.degree a := (mem_filter.mp ha).2
    have hdb : 2 < G.degree b := (mem_filter.mp hb).2
    have hdc : 2 < G.degree c := (mem_filter.mp hc).2
    omega
  push Not at h3
  obtain ⟨a, ha⟩ := h3
  have hda : G.degree a = 4 := le_antisymm (hd4 a) ha
  have clique_neighbor (x : Fin n) (hx : G.degree x = 4)
      {b : Fin n} (hb : b ∈ A) (hxb : x ≠ b) : G.Adj x b := by
    by_contra hnxb
    obtain ⟨c, hc, hxc, hbc, hnxc, hnbc⟩ :=
      exists_outside_neighborhoods G S x b (by have := hd4 b; omega)
    have hbnd := triple_bound hxb hxc hbc hnxc hnbc
    rw [ite_eq_right hnxb] at hbnd
    have hdb : 2 < G.degree b := (mem_filter.mp hb).2
    have hdc : 1 < G.degree c := (mem_filter.mp hc).2
    omega
  have hA_le : A.card ≤ 5 := by
    have hsub : A ⊆ closedNeighbors G a := by
      intro b hb
      by_contra hout
      obtain ⟨hab, hnab⟩ := outside_closedNeighbors G hout
      exact hnab (clique_neighbor a hda hb hab)
    have h := card_le_card hsub
    rw [card_closedNeighbors, hda] at h
    exact h
  have h := degree_sum_le_of_degree_le (low := 2) G hd4
  rw [Fintype.card_fin, hE] at h
  change 2 * (k + 9) ≤ n * 2 + (4 - 2) * A.card at h
  omega

private theorem outer_interval_upper (k n : ℕ) (hk : 60 ≤ k) (hn : 61 ≤ n)
    (hnk : n ≤ k + 3) (hkn : k + 10 ≤ (3 * n) / 2) {X : Finset (Edge n)}
    (hX : OuterShortest X k) : X.card ≤ n.choose 2 - k - 10 := by
  have hc := (interval_choose_budget hn hkn).trans (Nat.choose_le_choose 2
    (show n - 3 ≤ n by omega))
  have hb := interval_budget hn hkn
  by_contra! hlarge
  obtain ⟨Y, hY, hF⟩ := thin_to_omissions_of_budget (m := k + 9)
    hb (by omega) X ((outer_shortest_bridge X hb).mp hX) (by omega)
  exact outer_interval_omissions_forbidden k n hk hn hnk hkn Y hY hF

/-- The matching joining each index below `m` to the index `m` places after it. -/
private def offsetMatching (n m : ℕ) : SimpleGraph (Fin n) where
  Adj x y := (x.val < m ∧ y.val = x.val + m) ∨ (y.val < m ∧ x.val = y.val + m)
  symm.symm _ _ := Or.symm
  loopless.irrefl x := by omega

private instance offsetMatchingDecidableAdj (n m : ℕ) : DecidableRel (offsetMatching n m).Adj := by
  unfold offsetMatching
  infer_instance

private theorem offsetMatching_degree_le (n m : ℕ) (x : Fin n) :
    (offsetMatching n m).degree x ≤ 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← not_lt, one_lt_card]
  rintro ⟨y, hy, z, hz, hyz⟩
  have hy' := ((offsetMatching n m).mem_neighborFinset x y).mp hy
  have hz' := ((offsetMatching n m).mem_neighborFinset x z).mp hz
  change (_ ∧ _) ∨ (_ ∧ _) at hy' hz'
  apply hyz
  apply Fin.ext
  rcases hy' with ⟨h, he⟩ | ⟨h, he⟩ <;>
    rcases hz' with ⟨h', he'⟩ | ⟨h', he'⟩ <;> omega

private def offsetEdge {n m : ℕ} (h : 2 * m ≤ n) (i : Fin m) : Sym2 (Fin n) :=
  s(⟨i.val, by have := i.isLt; omega⟩, ⟨i.val + m, by have := i.isLt; omega⟩)

private theorem offsetMatching_card {n m : ℕ} (h : 2 * m ≤ n) :
    (offsetMatching n m).edgeFinset.card = m := by
  have he : (offsetMatching n m).edgeFinset = univ.image (offsetEdge h) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change (_ ∧ _) ∨ (_ ∧ _) ↔ _
      constructor
      · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
        · exact mem_image.mpr ⟨⟨x.val, hx⟩, mem_univ _, Sym2.eq_iff.mpr
            (Or.inl ⟨Fin.ext rfl, Fin.ext hy.symm⟩)⟩
        · exact mem_image.mpr ⟨⟨y.val, hy⟩, mem_univ _, Sym2.eq_iff.mpr
            (Or.inr ⟨Fin.ext rfl, Fin.ext hx.symm⟩)⟩
      · intro he
        obtain ⟨i, _, hi⟩ := mem_image.mp he
        rcases Sym2.eq_iff.mp hi with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · exact Or.inl ⟨hx ▸ i.isLt, (congrArg Fin.val hy).symm.trans
            (congrArg (fun v : Fin n => v.val + m) hx)⟩
        · exact Or.inr ⟨hy ▸ i.isLt, (congrArg Fin.val hx).symm.trans
            (congrArg (fun v : Fin n => v.val + m) hy)⟩
  rw [he, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  apply Fin.ext
  rcases Sym2.eq_iff.mp hij with ⟨hij, _⟩ | ⟨hij, _⟩
  · exact congrArg (fun v : Fin n => v.val) hij
  · have h' := congrArg Fin.val hij
    change i.val = j.val + m at h'
    have := i.isLt
    omega

private theorem offsetMatching_right_bound {n m : ℕ} {x y : Fin n}
    (h : (offsetMatching n m).Adj x y) : x.val < 2 * m ∧ y.val < 2 * m := by
  change (_ ∧ _) ∨ (_ ∧ _) at h
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega

private theorem cycle_nonadj_of_shift {n m : ℕ} (hm : 2 ≤ m) (hn : m + 2 ≤ n)
    {x y : Fin n} (hxy : y.val = x.val + m) : ¬(SimpleGraph.cycleGraph n).Adj x y := by
  intro h
  have hyx : x < y := by change x.val < y.val; omega
  have h := SimpleGraph.cycleGraph_adj'.mp h
  have hmod : (n - y.val + x.val) % n = n - y.val + x.val :=
    Nat.mod_eq_of_lt (by have := y.isLt; omega)
  rw [Fin.val_sub x y, hmod, Fin.sub_val_of_le hyx.le] at h
  have := y.isLt
  omega

private theorem offsetMatching_disjoint_cycle {n : ℕ} (hn : 4 ≤ n) :
    Disjoint (SimpleGraph.cycleGraph n) (offsetMatching n (n / 2)) := by
  rw [SimpleGraph.disjoint_left]
  intro x y hC hM
  change (_ ∧ _) ∨ (_ ∧ _) at hM
  rcases hM with ⟨_, he⟩ | ⟨_, he⟩
  · exact cycle_nonadj_of_shift (by omega) (by omega) he hC
  · exact cycle_nonadj_of_shift (by omega) (by omega) he hC.symm

open scoped Classical in
private theorem degree_sup_le {V : Type*} [Fintype V] (G H : SimpleGraph V) (v : V) :
    (G ⊔ H).degree v ≤ G.degree v + H.degree v := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_sup]
  exact card_union_le _ _

/-- A cycle with the matching from the first half of the indices to the second half. -/
private def cycleDiameterGraph (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.cycleGraph n ⊔ offsetMatching n (n / 2)

open scoped Classical in
/-- The cycle and diameter matching supply `n + n / 2` edges at degree at most three. -/
private theorem cycle_diameter_subcubic (n : ℕ) (hn : 4 ≤ n) :
    (cycleDiameterGraph n).edgeFinset.card = n + n / 2 ∧
      ∀ v, (cycleDiameterGraph n).degree v ≤ 3 := by
  let C := SimpleGraph.cycleGraph n
  let M := offsetMatching n (n / 2)
  have hdeg (v : Fin n) : C.degree v = 2 := by
    dsimp only [C]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
    rw [← SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet]
    exact SimpleGraph.cycleGraph_degree_three_le
  refine ⟨?_, ?_⟩
  · have hc := C.sum_degrees_eq_twice_card_edges
    simp only [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hc
    have hm : M.edgeFinset.card = n / 2 := offsetMatching_card (by omega)
    have hC : C.edgeSet.ncard = n := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hM : M.edgeSet.ncard = n / 2 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hm]
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    change (C ⊔ M).edgeSet.ncard = _
    rw [SimpleGraph.edgeSet_sup,
      Set.ncard_union_eq (SimpleGraph.disjoint_edgeSet.mpr (offsetMatching_disjoint_cycle hn)),
      hC, hM]
  · intro v
    have hc : (C.neighborSet v).ncard = 2 := by
      simpa only [SimpleGraph.ncard_neighborSet] using hdeg v
    have hm : (M.neighborSet v).ncard ≤ 1 := by
      simpa only [SimpleGraph.ncard_neighborSet, M] using offsetMatching_degree_le n (n / 2) v
    have hd := degree_sup_le C M v
    simp only [← SimpleGraph.ncard_neighborSet] at hd ⊢
    change ((C ⊔ M).neighborSet v).ncard ≤ 3
    omega

private theorem omittedGraph_mono {n : ℕ} {Y Z : Finset (Edge n)} (h : Y ⊆ Z) :
    omittedGraph Y ≤ omittedGraph Z := by
  classical
  rw [← SimpleGraph.edgeFinset_subset_edgeFinset]
  intro e he
  obtain ⟨p, hp, hpe⟩ := (omitted_mem Y e).mp he
  exact (omitted_mem Z e).mpr ⟨p, h hp, hpe⟩

private theorem outer_interval_attains (k n : ℕ) (hn : 61 ≤ n) (hkn : k + 10 ≤ (3 * n) / 2) :
    ∃ X : Finset (Edge n), X.card = n.choose 2 - k - 10 ∧ OuterShortest X k := by
  classical
  let G := cycleDiameterGraph n
  obtain ⟨hG, hdeg⟩ := cycle_diameter_subcubic n (by omega)
  let Z := graphOmissions G
  have hZ : Z.card = n + n / 2 := (graphOmissions_card G).trans hG
  obtain ⟨Y, hYZ, hY⟩ := exists_subset_card_eq (show k + 10 ≤ Z.card by omega)
  have hsub : omittedGraph Y ≤ G := by
    rw [← graphOmissions_roundtrip G]
    exact omittedGraph_mono hYZ
  have hcap (v : Fin n) : (omittedGraph Y).degree v ≤ 3 :=
    (SimpleGraph.degree_le_of_le (v := v) hsub).trans (hdeg v)
  have hF : OmissionFeasible Y 1 k := (omissionFeasible_iff_touching Y).mpr (by
    intro T hT _
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
    have ht := touching_add_internal (omittedGraph Y) hab hac hbc
    have := hcap a
    have := hcap b
    have := hcap c
    omega)
  have hb := interval_budget hn hkn
  refine ⟨univ \ Y, ?_, (outer_shortest_bridge _ hb).mpr
    ((tripleFeasible_compl_of_budget hb Y).mpr hF)⟩
  rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hY]
  omega

/-- The attained outer shortest-path visibility maximum over the subcubic interval. -/
theorem outer_interval_exact (k n : ℕ) (hk : 60 ≤ k) (hn : 61 ≤ n)
    (hnk : n ≤ k + 3) (hkn : k + 10 ≤ (3 * n) / 2) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), X.card = q ∧ OuterShortest X k}
      (n.choose 2 - k - 10) :=
  ⟨outer_interval_attains k n hn hkn, by
    rintro _ ⟨X, rfl, hX⟩
    exact outer_interval_upper k n hk hn hnk hkn hX⟩

private theorem mutual_interval_attains_omissions (k n : ℕ) (hn : 61 ≤ n)
    (hnk : n ≤ k + 3) (hkn : k + 10 ≤ (3 * n) / 2) :
    ∃ Y : Finset (Edge n), Y.card = k + 7 ∧ OmissionFeasible Y 2 k := by
  classical
  let m := k + 8 - n
  let a : Fin n := ⟨n - 1, by omega⟩
  have hm : 2 * m ≤ n - 1 := by dsimp only [m]; omega
  let M := offsetMatching n m
  let S := SimpleGraph.starGraph a
  let G := S ⊔ M
  let _ : DecidableRel G.Adj := Classical.decRel _
  let Y := graphOmissions G
  have hM : ∀ v, ¬M.Adj a v := by
    intro v hv
    have h := (offsetMatching_right_bound hv).1
    change n - 1 < 2 * m at h
    omega
  have hs_eq : S.edgeFinset = S.incidenceFinset a := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [S.incidenceFinset_eq_filter, mem_filter, SimpleGraph.mem_edgeFinset]
      change S.Adj x y ↔ S.Adj x y ∧ a ∈ s(x, y)
      simp only [S, SimpleGraph.starGraph_adj, Sym2.mem_iff]
      grind
  have hDis : Disjoint S M := by
    rw [SimpleGraph.disjoint_left]
    intro x y hs h
    rcases (SimpleGraph.starGraph_adj.mp hs).2 with rfl | rfl
    · exact hM _ h
    · exact hM _ h.symm
  have hs : S.edgeSet.ncard = n - 1 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hs_eq,
      S.card_incidenceFinset_eq_degree, SimpleGraph.degree_starGraph_center, Fintype.card_fin]
  have hmc : M.edgeSet.ncard = m := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, offsetMatching_card (by omega)]
  have hY : Y.card = k + 7 := by
    rw [show Y = graphOmissions G from rfl, graphOmissions_card,
      ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    change (S ⊔ M).edgeSet.ncard = _
    rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq (SimpleGraph.disjoint_edgeSet.mpr hDis),
      hs, hmc]
    dsimp only [m]
    omega
  have hdeg (v : Fin n) (hv : v ≠ a) : G.degree v ≤ 2 := by
    have hG := degree_sup_le S M v
    have hS : (S.neighborSet v).ncard = 1 := by
      simpa only [SimpleGraph.ncard_neighborSet] using SimpleGraph.degree_starGraph_of_ne_center hv
    have hMd : (M.neighborSet v).ncard ≤ 1 := by
      simpa only [SimpleGraph.ncard_neighborSet] using offsetMatching_degree_le n m v
    simp only [← SimpleGraph.ncard_neighborSet] at hG ⊢
    change ((S ⊔ M).neighborSet v).ncard ≤ 2
    omega
  have hau : G.IsUniversal a :=
    SimpleGraph.starGraph_le_iff.mp (show S ≤ G from le_sup_left)
  refine ⟨Y, hY, (omissionFeasible_iff_touching Y).mpr ?_⟩
  intro T hT hAct
  have hRound : omittedGraph Y = G := graphOmissions_roundtrip G
  rw [hRound] at hAct ⊢
  have hTouch : (touching G T).card ≤ 6 := by
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hT
    have hi := internal_triple_card G hxy hxz hyz
    have hxa : x ≠ a := by
      rintro rfl
      simp only [ite_eq_left (hau hxy), ite_eq_left (hau hxz)] at hi
      split_ifs at hi <;> omega
    have hya : y ≠ a := by
      rintro rfl
      simp only [ite_eq_left ((hau hxy.symm).symm), ite_eq_left (hau hyz)] at hi
      split_ifs at hi <;> omega
    have hza : z ≠ a := by
      rintro rfl
      simp only [ite_eq_left ((hau hxz.symm).symm), ite_eq_left ((hau hyz.symm).symm)] at hi
      split_ifs at hi <;> omega
    have ht := touching_add_internal G hxy hxz hyz
    have := hdeg x hxa
    have := hdeg y hya
    have := hdeg z hza
    omega
  omega

private theorem mutual_interval_attains (k n : ℕ) (hn : 61 ≤ n)
    (hnk : n ≤ k + 3) (hkn : k + 10 ≤ (3 * n) / 2) :
    ∃ X : Finset (Edge n), X.card = n.choose 2 - k - 7 ∧ MutualShortest X k := by
  obtain ⟨Y, hY, hF⟩ := mutual_interval_attains_omissions k n hn hnk hkn
  have hb := interval_budget hn hkn
  refine ⟨univ \ Y, ?_, (mutual_shortest_bridge _ hb).mpr
    ((tripleFeasible_compl_of_budget hb Y).mpr hF)⟩
  rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hY]
  omega

private theorem mutual_active_of_no_universal {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hne : ∀ a, ¬G.IsUniversal a) (he : G.edgeFinset.card < 2 * n - 4)
    (a : Fin n) :
    ∃ T : Finset (Fin n), T.card = 3 ∧ a ∈ T ∧ (internal G T).card ≤ 1 := by
  have hna : ¬ ∀ b, a ≠ b → G.Adj a b := hne a
  push Not at hna
  obtain ⟨b, hab, hnab⟩ := hna
  -- If the third vertex cannot supply a second selected pair, a and b
  -- have disjoint incidence sets of size at least n - 2 each.
  have hex : ∃ c, a ≠ c ∧ b ≠ c ∧ (¬G.Adj a c ∨ ¬G.Adj b c) := by
    by_contra! hc
    have hcard (v : Fin n) (hv : ∀ c, a ≠ c → b ≠ c → G.Adj v c) :
        n - 2 ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : univ \ ({a, b} : Finset (Fin n)) ⊆ G.neighborFinset v := by
        intro c h
        have hn := (mem_sdiff.mp h).2
        exact (G.mem_neighborFinset v c).mpr (hv c
          (fun e => hn (by simp [← e])) (fun e => hn (by simp [← e])))
      have h := card_le_card hsub
      rwa [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hab] at h
    have ha := hcard a (fun c hac hbc => (hc c hac hbc).1)
    have hb := hcard b (fun c hac hbc => (hc c hac hbc).2)
    have hd : Disjoint (G.incidenceFinset a) (G.incidenceFinset b) := by
      refine disjoint_left.mpr (fun e he₁ he₂ => ?_)
      rw [G.incidenceFinset_eq_filter, mem_filter] at he₁ he₂
      have h := (Sym2.mem_and_mem_iff hab).mp ⟨he₁.2, he₂.2⟩
      exact hnab (SimpleGraph.mem_edgeFinset.mp (h ▸ he₁.1))
    have hsum := card_le_card (union_subset
      (show G.incidenceFinset a ⊆ G.edgeFinset by rw [G.incidenceFinset_eq_filter]; exact filter_subset _ _)
      (show G.incidenceFinset b ⊆ G.edgeFinset by rw [G.incidenceFinset_eq_filter]; exact filter_subset _ _))
    rw [card_union_of_disjoint hd, G.card_incidenceFinset_eq_degree,
      G.card_incidenceFinset_eq_degree] at hsum
    omega
  obtain ⟨c, hac, hbc, hn⟩ := hex
  refine ⟨{a, b, c}, by simp [hab, hac, hbc], mem_insert_self _ _, ?_⟩
  rw [internal_triple_card G hab hac hbc, ite_eq_right hnab, Nat.zero_add]
  rcases hn with hn | hn <;> rw [ite_eq_right hn] <;> split_ifs <;> decide

private theorem mutual_interval_omissions_forbidden_of_no_universal (k n : ℕ) (hk : 60 ≤ k)
    (hn : 61 ≤ n) (hnk : n ≤ k + 3) (hkn : k + 10 ≤ (3 * n) / 2)
    (Y : Finset (Edge n)) (hy : Y.card = k + 6)
    (hne : ∀ a, ¬(omittedGraph Y).IsUniversal a) : ¬OmissionFeasible Y 2 k := by
  classical
  intro hY
  let G := omittedGraph Y
  have hc : G.edgeFinset.card = k + 6 := (omitted_card Y).trans hy
  have hcap (T : Finset (Fin n)) (hT : T.card = 3) (hI : (internal G T).card ≤ 1) :
      (touching G T).card ≤ 5 := by
    have h := (omissionFeasible_iff_touching Y).mp hY T hT (by change 2 + (internal G T).card ≤ 3; omega)
    change (touching G T).card + (k + 1) ≤ Y.card at h
    omega
  have hd (v : Fin n) : G.degree v ≤ 5 := by
    obtain ⟨T, hT, hv, hi⟩ := mutual_active_of_no_universal G hne (by omega) v
    have h := card_le_card (show G.incidenceFinset v ⊆ touching G T from
      fun e he => mem_biUnion.mpr ⟨v, hv, he⟩)
    rw [G.card_incidenceFinset_eq_degree] at h
    exact h.trans (hcap T hT hi)
  let S : Finset (Fin n) := {v | 1 < G.degree v}
  have hS : 17 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 1) G hd
    rw [Fintype.card_fin, hc] at h
    change 2 * (k + 6) ≤ n * 1 + (5 - 1) * S.card at h
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b, hb, hab, _, hnab, _⟩ :=
    exists_outside_neighborhoods G S a a (by have := hd a; omega)
  obtain ⟨c, hc, hac, hbc, hnac, hnbc⟩ :=
    exists_outside_neighborhoods G S a b (by have := hd a; have := hd b; omega)
  have hi : (internal G {a, b, c}).card = 0 := by
    simpa [hnab, hnac, hnbc] using internal_triple_card G hab hac hbc
  have ht := touching_add_internal G hab hac hbc
  have h := hcap {a, b, c} (by simp [hab, hac, hbc]) (by omega)
  have hda := (mem_filter.mp ha).2
  have hdb := (mem_filter.mp hb).2
  have hdc := (mem_filter.mp hc).2
  omega

/-- A sparse residual graph with at least three edges admits a triple avoiding
a given isolate, with at most one induced edge and at least three touched edges. -/
private theorem sparse_triple {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (a : Fin n) (ha : H.IsIsolated a) (he : 3 ≤ H.edgeFinset.card)
    (hsparse : 2 * H.edgeFinset.card + 3 ≤ n) :
    ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ a ∧ y ≠ a ∧ z ≠ a ∧
      (internal H {x, y, z}).card ≤ 1 ∧
      3 + (internal H {x, y, z}).card ≤ H.degree x + H.degree y + H.degree z := by
  let P : Finset (Fin n) := univ.filter (fun v => 0 < H.degree v)
  have hp (v : Fin n) : v ∈ P ↔ 0 < H.degree v := by simp [P]
  have hpa (v : Fin n) (hv : 0 < H.degree v) : v ≠ a := by
    rintro rfl
    exact ((H.degree_pos v).mp hv) ha
  have hdim := H.sum_degrees_eq_twice_card_edges
  have hP : P.card ≤ 2 * H.edgeFinset.card := by
    rw [← hdim]
    calc
      P.card = ∑ _v ∈ P, 1 := by simp
      _ ≤ ∑ v ∈ P, H.degree v := sum_le_sum (fun v hv => (hp v).mp hv)
      _ ≤ ∑ v, H.degree v := sum_le_sum_of_subset (subset_univ _)
  let I : Finset (Fin n) := univ \ insert a P
  have hI : 2 ≤ I.card := by
    have h := card_insert_le a P
    dsimp only [I]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have hiso (v : Fin n) (hv : v ∈ I) : v ≠ a ∧ H.IsIsolated v := by
    have hh : v ∉ insert a P := (mem_sdiff.mp hv).2
    exact ⟨fun h => hh (mem_insert.mpr (Or.inl h)),
      not_not.mp (fun h => hh (mem_insert_of_mem ((hp v).mpr ((H.degree_pos v).mpr h))))⟩
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < I.card by omega)
  have hi' := hiso i hi
  have hj' := hiso j hj
  have pack {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hz : H.IsIsolated z)
      (hscore : 3 + (if H.Adj x y then 1 else 0) ≤ H.degree x + H.degree y) :
      (internal H {x, y, z}).card ≤ 1 ∧
        3 + (internal H {x, y, z}).card ≤ H.degree x + H.degree y + H.degree z := by
    have hx := internal_triple_card H hxy hxz hyz
    simp only [ite_eq_right (fun h => hz x h.symm : ¬ H.Adj x z),
      ite_eq_right (fun h => hz y h.symm : ¬ H.Adj y z), Nat.add_zero] at hx
    rw [hx]
    split_ifs at hscore ⊢ <;> omega
  by_cases hall : ∀ v, H.degree v ≤ 2
  · by_cases hlow : ∀ v, H.degree v ≤ 1
    · have hp6 : 6 ≤ P.card := by
        have h := degree_sum_le_of_degree_le (low := 0) H hlow
        change 2 * H.edgeFinset.card ≤ n * 0 + (1 - 0) * P.card at h
        omega
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < P.card by omega)
      obtain ⟨y, hy, hxy, _, hnxy, _⟩ :=
        exists_outside_neighborhoods H P x x (by have := hlow x; omega)
      obtain ⟨z, hz, hxz, hyz, hnxz, hnyz⟩ :=
        exists_outside_neighborhoods H P x y (by have := hlow x; have := hlow y; omega)
      have hdx := (hp x).mp hx
      have hdy := (hp y).mp hy
      have hdz := (hp z).mp hz
      have hI : (internal H {x, y, z}).card = 0 := by
        simpa [hnxy, hnxz, hnyz] using internal_triple_card H hxy hxz hyz
      exact ⟨x, y, z, hxy, hxz, hyz, hpa x hdx, hpa y hdy, hpa z hdz, by omega, by omega⟩
    · push Not at hlow
      obtain ⟨x, hx⟩ := hlow
      have hdx : H.degree x = 2 := by have := hall x; omega
      obtain ⟨e, heH, hex⟩ := exists_mem_notMem_of_card_lt_card
        (show (H.incidenceFinset x).card < H.edgeFinset.card by
          rw [H.card_incidenceFinset_eq_degree, hdx]
          omega)
      have hrep : ∃ y w, e = s(y, w) := by
        induction e using Sym2.inductionOn with
        | _ y w => exact ⟨y, w, rfl⟩
      obtain ⟨y, w, rfl⟩ := hrep
      have hyw : H.Adj y w := SimpleGraph.mem_edgeFinset.mp heH
      have hnot : x ∉ s(y, w) := by
        intro hx
        exact hex (by rw [H.incidenceFinset_eq_filter]; exact mem_filter.mpr ⟨heH, hx⟩)
      have hxy : x ≠ y := fun h => hnot (by simp [h])
      have hxw : x ≠ w := fun h => hnot (by simp [h])
      have hdy := hyw.degree_pos_left
      have hxi : x ≠ i := fun h => ((H.degree_pos x).mp (show 0 < H.degree x by omega)) (h ▸ hi'.2)
      have hyi : y ≠ i := fun h => ((H.degree_pos y).mp hdy) (h ▸ hi'.2)
      have hscore : 3 + (if H.Adj x y then 1 else 0) ≤ H.degree x + H.degree y := by
        split_ifs with h
        · have hd : 1 < H.degree y := by
            rw [← H.card_neighborFinset_eq_degree, one_lt_card]
            exact ⟨x, (H.mem_neighborFinset y x).mpr h.symm,
              w, (H.mem_neighborFinset y w).mpr hyw, hxw⟩
          omega
        · omega
      exact ⟨x, y, i, hxy, hxi, hyi, hpa x (by omega), hpa y hdy, hi'.1,
        pack hxy hxi hyi hi'.2 hscore⟩
  · push Not at hall
    obtain ⟨x, hx⟩ := hall
    have hpos : 0 < H.degree x := by omega
    have hxi : x ≠ i := fun h => ((H.degree_pos x).mp hpos) (h ▸ hi'.2)
    have hxj : x ≠ j := fun h => ((H.degree_pos x).mp hpos) (h ▸ hj'.2)
    have hnx : ¬H.Adj x i := fun h => hi'.2 x h.symm
    refine ⟨x, i, j, hxi, hxj, hij, hpa x hpos, hi'.1, hj'.1,
      pack hxi hxj hij hj'.2 ?_⟩
    rw [ite_eq_right hnx]
    omega

private theorem universal_interval_triple {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (a : Fin n) (ha : G.IsUniversal a) (hn : 1 ≤ n)
    (hmin : n + 2 ≤ G.edgeFinset.card)
    (hsparse : 2 * (G.edgeFinset.card - (n - 1)) + 3 ≤ n) :
    ∃ T : Finset (Fin n), T.card = 3 ∧ (internal G T).card ≤ 1 ∧
      6 ≤ (touching G T).card := by
  let H := G \ SimpleGraph.starGraph a
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hAdj (x y : Fin n) : H.Adj x y ↔ G.Adj x y ∧ x ≠ a ∧ y ≠ a := by
    change G.Adj x y ∧ ¬(SimpleGraph.starGraph a).Adj x y ↔ _
    rw [SimpleGraph.starGraph_adj]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, fun e => h' ⟨h.ne, Or.inl e⟩, fun e => h' ⟨h.ne, Or.inr e⟩⟩
    · rintro ⟨h, hxa, hya⟩
      exact ⟨h, fun h' => h'.2.elim hxa hya⟩
  have hiso : H.IsIsolated a := fun y h => ((hAdj a y).mp h).2.1 rfl
  have hE : H.edgeFinset = G.edgeFinset.filter (fun e => a ∉ e) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hAdj, Sym2.mem_iff]
      simp only [not_or, ne_eq, eq_comm (a := a)]
  have hsum := card_filter_add_card_filter_not (s := G.edgeFinset) (fun e => a ∈ e)
  rw [← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree,
    (G.degree_eq_card_sub_one a).mpr ha, Fintype.card_fin, ← hE] at hsum
  have hH : H.edgeFinset.card = G.edgeFinset.card - (n - 1) := by omega
  obtain ⟨x, y, z, hxy, hxz, hyz, hxa, hya, hza, hi, ht⟩ :=
    sparse_triple H a hiso (by
      simp only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at hH hmin ⊢
      omega) (by
      simp only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at hH hsparse ⊢
      omega)
  have hI : internal G {x, y, z} = internal H {x, y, z} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [internal, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hAdj]
      constructor
      · rintro ⟨h, huv⟩
        have hnot : a ∉ ({x, y, z} : Finset (Fin n)) := by simp [Ne.symm hxa, Ne.symm hya, Ne.symm hza]
        exact ⟨⟨h, fun h => hnot (huv (Sym2.mem_toFinset.mpr (by simp [h]))),
          fun h => hnot (huv (Sym2.mem_toFinset.mpr (by simp [h])))⟩, huv⟩
      · rintro ⟨⟨h, _, _⟩, huv⟩
        exact ⟨h, huv⟩
  have hdeg (v : Fin n) (hv : v ≠ a) : G.degree v = H.degree v + 1 := by
    have hN : G.neighborFinset v = insert a (H.neighborFinset v) := by
      ext w
      rw [G.mem_neighborFinset, mem_insert, H.mem_neighborFinset, hAdj]
      by_cases hw : w = a
      · subst w
        simp [((ha hv.symm).symm : G.Adj v a)]
      · simp [hv, hw]
    have hna : a ∉ H.neighborFinset v := fun h =>
      ((hAdj v a).mp ((H.mem_neighborFinset v a).mp h)).2.2 rfl
    rw [← G.card_neighborFinset_eq_degree, hN, card_insert_of_notMem hna,
      H.card_neighborFinset_eq_degree]
  have hTouch := touching_add_internal G hxy hxz hyz
  rw [hI, hdeg x hxa, hdeg y hya, hdeg z hza] at hTouch
  exact ⟨{x, y, z}, by simp [hxy, hxz, hyz], by rwa [hI], by omega⟩

private theorem mutual_interval_omissions_forbidden (k n : ℕ) (hk : 60 ≤ k) (hn : 61 ≤ n)
    (hnk : n ≤ k + 3) (hkn : k + 10 ≤ (3 * n) / 2)
    (Y : Finset (Edge n)) (hy : Y.card = k + 6) : ¬OmissionFeasible Y 2 k := by
  classical
  by_cases hu : ∃ a, (omittedGraph Y).IsUniversal a
  · intro hY
    obtain ⟨a, ha⟩ := hu
    have hc := omitted_card Y
    rw [hy] at hc
    obtain ⟨T, hT, hi, ht⟩ := universal_interval_triple (omittedGraph Y) a ha
      (by omega) (by omega) (by omega)
    have h := (omissionFeasible_iff_touching Y).mp hY T hT (by omega)
    omega
  · push Not at hu
    exact mutual_interval_omissions_forbidden_of_no_universal k n hk hn hnk hkn Y hy hu

private theorem mutual_interval_upper (k n : ℕ) (hk : 60 ≤ k) (hn : 61 ≤ n)
    (hnk : n ≤ k + 3) (hkn : k + 10 ≤ (3 * n) / 2) {X : Finset (Edge n)}
    (hX : MutualShortest X k) : X.card ≤ n.choose 2 - k - 7 := by
  have hc := (interval_choose_budget hn hkn).trans (Nat.choose_le_choose 2
    (show n - 3 ≤ n by omega))
  have hb := interval_budget hn hkn
  by_contra! hlarge
  obtain ⟨Y, hY, hF⟩ := thin_to_omissions_of_budget (m := k + 6)
    hb (by omega) X ((mutual_shortest_bridge X hb).mp hX) (by omega)
  exact mutual_interval_omissions_forbidden k n hk hn hnk hkn Y hY hF

/-- The attained mutual shortest-path visibility maximum over the subcubic interval. -/
theorem mutual_interval_exact (k n : ℕ) (hk : 60 ≤ k) (hn : 61 ≤ n)
    (hnk : n ≤ k + 3) (hkn : k + 10 ≤ (3 * n) / 2) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), X.card = q ∧ MutualShortest X k}
      (n.choose 2 - k - 7) :=
  ⟨mutual_interval_attains k n hn hnk hkn, by
    rintro _ ⟨X, rfl, hX⟩
    exact mutual_interval_upper k n hk hn hnk hkn hX⟩

end

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

