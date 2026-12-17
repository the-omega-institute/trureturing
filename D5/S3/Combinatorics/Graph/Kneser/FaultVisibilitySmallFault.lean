/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySmallFault
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilitySmallFault
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Uniform exact mutual and outer Kneser visibility in the small-fault interval. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityFour

/-! Omega original.

For natural `k` and `n` with `k + 9 ≤ n` and `n ≤ 2 * k + 5`, the mutual and
outer shortest-path visibility maxima in `K(n, 2)` are both
`n.choose 2 - k - 7`. The degree obstruction handles the new small-fault
range, while the existing path construction and original-graph bridges
provide attainment. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.SmallFault

open Finset DegreeTriple
open scoped BigOperators

section


variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The degree sum can be bounded by one vertex, its neighbors and a set
covering the remaining vertices of positive degree. -/
private theorem sum_bound_at_vertex (a : V) (S : Finset V) (l r : ℕ)
    (hcover : ∀ b, b ∉ closedNeighbors G a → 0 < G.degree b → b ∈ S)
    (hneighbor : ∀ b, G.Adj a b → G.degree b ≤ l)
    (houtside : ∀ b ∈ S, G.degree b ≤ r) :
    2 * G.edgeFinset.card ≤ G.degree a + G.degree a * l + S.card * r := by
  have hpoint (b : V) : G.degree b ≤
      (if b = a then G.degree a else 0) +
        (if b ∈ G.neighborFinset a then l else 0) + (if b ∈ S then r else 0) := by
    by_cases hba : b = a
    · subst b
      simp
    by_cases hab : b ∈ G.neighborFinset a
    · have h := hneighbor b ((G.mem_neighborFinset a b).mp hab)
      simp only [ite_eq_right hba, ite_eq_left hab, zero_add]
      omega
    by_cases hb : b ∈ S
    · simpa [hba, hab, hb] using houtside b hb
    have hclosed : b ∉ closedNeighbors G a := by simp [closedNeighbors, hba, hab]
    have hzero : G.degree b = 0 :=
      Nat.eq_zero_of_not_pos (fun hp => hb (hcover b hclosed hp))
    simp [hzero]
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun b _ => hpoint b)
  rw [G.sum_degrees_eq_twice_card_edges, sum_add_distrib, sum_add_distrib] at hsum
  simpa only [sum_ite_eq', mem_univ, ite_true, sum_ite_mem, sum_const, smul_eq_mul,
    univ_inter, G.card_neighborFinset_eq_degree] using hsum

private theorem degree_sum_of_no_triple
    (hno : ∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 1 → (touching G T).card ≤ 5)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnac : ¬G.Adj a c) (hnbc : ¬G.Adj b c) :
    G.degree a + G.degree b + G.degree c ≤ 5 + (if G.Adj a b then 1 else 0) := by
  have htouch := hno {a, b, c} (by simp [hab, hac, hbc])
    (internal_triple_le_one G hnac hnbc)
  rw [← touching_triple G hab hac hbc hnac hnbc]
  exact Nat.add_le_add_right htouch _

/-- A graph with no triple of the indicated kind has degree at most five
and satisfies a pairwise degree bound. -/
private theorem degree_bounds_of_no_triple
    (hsparse : G.edgeFinset.card + 3 ≤ Fintype.card V)
    (hlarge : 10 ≤ G.edgeFinset.card)
    (hno : ∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 1 → (touching G T).card ≤ 5) :
    (∀ v, G.degree v ≤ 5) ∧
      (∀ a b, a ≠ b → G.degree a + G.degree b ≤ 5 + (if G.Adj a b then 1 else 0)) := by
  have hdegree (v : V) : G.degree v ≤ 5 := by
    have hinc := G.degree_le_card_edgeFinset v
    let S := (univ : Finset V) \ closedNeighbors G v
    have hS : 1 < S.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_closedNeighbors]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hS
    have ⟨hva, hnva⟩ := outside_closedNeighbors G (mem_sdiff.mp ha).2
    have ⟨hvb, hnvb⟩ := outside_closedNeighbors G (mem_sdiff.mp hb).2
    have htouch := hno {a, b, v} (by simp [hab, hva.symm, hvb.symm])
      (internal_triple_le_one G (fun h => hnva h.symm) (fun h => hnvb h.symm))
    exact (degree_le_touching G (show v ∈ ({a, b, v} : Finset V) by simp)).trans htouch
  refine ⟨hdegree, ?_⟩
  intro a b hab
  have hcup : (closedNeighbors G a ∪ closedNeighbors G b).card ≤ 12 := by
    have hc := card_union_le (closedNeighbors G a) (closedNeighbors G b)
    rw [card_closedNeighbors, card_closedNeighbors] at hc
    have := hdegree a
    have := hdegree b
    omega
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card
    (t := (univ : Finset V)) (show (closedNeighbors G a ∪ closedNeighbors G b).card <
      (univ : Finset V).card by rw [card_univ]; omega)
  have ⟨hac, hnac⟩ := outside_closedNeighbors G (fun h => hc (mem_union_left _ h))
  have ⟨hbc, hnbc⟩ := outside_closedNeighbors G (fun h => hc (mem_union_right _ h))
  exact (Nat.le_add_right _ _).trans (degree_sum_of_no_triple G hno hab hac hbc hnac hnbc)

private theorem degree_le_three_of_no_triple
    (hlarge : 10 ≤ G.edgeFinset.card)
    (hno : ∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 1 → (touching G T).card ≤ 5)
    (hdegree : ∀ v, G.degree v ≤ 5)
    (hpair : ∀ a b, a ≠ b → G.degree a + G.degree b ≤ 5 + (if G.Adj a b then 1 else 0))
    (a : V) : G.degree a ≤ 3 := by
  by_contra! ha
  let S := (univ : Finset V).filter fun b => b ∉ closedNeighbors G a ∧ 0 < G.degree b
  have houtside (b : V) (hb : b ∈ S) : G.degree b ≤ 1 := by
    have ⟨hab, hnab⟩ := outside_closedNeighbors G (mem_filter.mp hb).2.1
    have hs := hpair a b hab
    rw [ite_eq_right hnab] at hs
    omega
  have hneighbor (b : V) (hab : G.Adj a b) : G.degree b ≤ 2 := by
    have hs := hpair a b hab.ne
    rw [ite_eq_left hab] at hs
    omega
  have hadj (b c : V) (hb : b ∈ S) (hc : c ∈ S) (hbc : b ≠ c) : G.Adj b c := by
    by_contra hnbc
    have ⟨hab, hnab⟩ := outside_closedNeighbors G (mem_filter.mp hb).2.1
    have ⟨hac, hnac⟩ := outside_closedNeighbors G (mem_filter.mp hc).2.1
    have hs := degree_sum_of_no_triple G hno hbc hab.symm hac.symm
      (fun h => hnab h.symm) (fun h => hnac h.symm)
    rw [ite_eq_right hnbc] at hs
    have := (mem_filter.mp hb).2.2
    have := (mem_filter.mp hc).2.2
    omega
  have hS : S.card ≤ 2 := by
    by_contra! hS
    obtain ⟨b, hb, c, hc, d, hd, hbc, hbd, hcd⟩ := two_lt_card.mp hS
    have hnbc := (G.mem_neighborFinset b c).mpr (hadj b c hb hc hbc)
    have hnbd := (G.mem_neighborFinset b d).mpr (hadj b d hb hd hbd)
    have htwo : 2 ≤ G.degree b := by
      rw [← G.card_neighborFinset_eq_degree]
      calc
        2 = ({c, d} : Finset V).card := by simp [hcd]
        _ ≤ _ := card_le_card (by simp [insert_subset_iff, hnbc, hnbd])
    have := houtside b hb
    omega
  have hsum := sum_bound_at_vertex G a S 2 1
    (fun b hb hp => mem_filter.mpr ⟨mem_univ b, hb, hp⟩) hneighbor houtside
  have := hdegree a
  omega

private theorem no_adjacent_degree_three
    (hlarge : 10 ≤ G.edgeFinset.card)
    (hno : ∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 1 → (touching G T).card ≤ 5)
    (hdegree : ∀ v, G.degree v ≤ 3)
    {a b : V} (ha : G.degree a = 3) (hb : G.degree b = 3) : ¬G.Adj a b := by
  intro hab
  let C := closedNeighbors G a ∪ closedNeighbors G b
  have hC : C.card ≤ 6 := by
    have hinter : ({a, b} : Finset V) ⊆ closedNeighbors G a ∩ closedNeighbors G b := by
      have hba := (G.mem_neighborFinset b a).mpr hab.symm
      have hab' := (G.mem_neighborFinset a b).mpr hab
      simp [closedNeighbors, insert_subset_iff, hba, hab']
    have hi := card_le_card hinter
    rw [card_insert_of_notMem (by simpa using hab.ne), card_singleton] at hi
    have hc := card_union_add_card_inter (closedNeighbors G a) (closedNeighbors G b)
    rw [card_closedNeighbors, card_closedNeighbors, ha, hb] at hc
    change C.card + _ = _ at hc
    omega
  have hzero (c : V) (hc : c ∉ C) : G.degree c = 0 := by
    have ⟨hac, hnac⟩ := outside_closedNeighbors G (fun h => hc (mem_union_left _ h))
    have ⟨hbc, hnbc⟩ := outside_closedNeighbors G (fun h => hc (mem_union_right _ h))
    have hs := degree_sum_of_no_triple G hno hab.ne hac hbc hnac hnbc
    rw [ite_eq_left hab] at hs
    omega
  have hsum := sum_le_card_nsmul C (fun c : V => G.degree c) 3 (fun c _ => hdegree c)
  rw [sum_subset (subset_univ C) (fun c _ hc => hzero c hc),
    G.sum_degrees_eq_twice_card_edges, smul_eq_mul] at hsum
  omega

private theorem no_degree_three
    (hlarge : 10 ≤ G.edgeFinset.card)
    (hexcess : Fintype.card V + 7 ≤ 2 * G.edgeFinset.card)
    (hno : ∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 1 → (touching G T).card ≤ 5)
    (hdegree : ∀ v, G.degree v ≤ 3)
    (hpair : ∀ a b, a ≠ b → G.degree a + G.degree b ≤ 5 + (if G.Adj a b then 1 else 0))
    {a : V} (ha : G.degree a = 3) : False := by
  have hneighbor (b : V) (hab : G.Adj a b) : G.degree b ≤ 2 := by
    by_contra! hb
    have hdb := hdegree b
    exact no_adjacent_degree_three G hlarge hno hdegree ha (by omega) hab
  have houtside (b : V) (hb : b ∉ closedNeighbors G a) : G.degree b ≤ 2 := by
    have ⟨hab, hnab⟩ := outside_closedNeighbors G hb
    have hs := hpair a b hab
    rw [ite_eq_right hnab] at hs
    omega
  by_cases htwo : ∃ b, b ∉ closedNeighbors G a ∧ G.degree b = 2
  · obtain ⟨b, hb, hdb⟩ := htwo
    have ⟨hab, hnab⟩ := outside_closedNeighbors G hb
    let S := (univ : Finset V).filter fun c => c ∉ closedNeighbors G a ∧ 0 < G.degree c
    have hcover (c : V) (hc : c ∉ closedNeighbors G a) (hp : 0 < G.degree c) :
        c ∈ S := mem_filter.mpr ⟨mem_univ c, hc, hp⟩
    have hsub : S ⊆ closedNeighbors G b := by
      intro c hc
      by_contra hcb
      have ⟨hac, hnac⟩ := outside_closedNeighbors G (mem_filter.mp hc).2.1
      have ⟨hbc, hnbc⟩ := outside_closedNeighbors G hcb
      have hs := degree_sum_of_no_triple G hno hab hac hbc hnac hnbc
      rw [ite_eq_right hnab] at hs
      have := (mem_filter.mp hc).2.2
      omega
    have hS := card_le_card hsub
    rw [card_closedNeighbors, hdb] at hS
    have hs := sum_bound_at_vertex G a S 2 2 hcover hneighbor
      (fun c hc => houtside c (mem_filter.mp hc).2.1)
    omega
  · let S := (univ : Finset V) \ closedNeighbors G a
    have hS : S.card = Fintype.card V - 4 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_closedNeighbors, ha]
    have hs := sum_bound_at_vertex G a S 2 1
      (fun b hb _ => mem_sdiff.mpr ⟨mem_univ b, hb⟩) hneighbor (by
        intro b hb
        have hbc := (mem_sdiff.mp hb).2
        have hd := houtside b hbc
        by_contra! h
        exact htwo ⟨b, hbc, by omega⟩)
    omega

private theorem no_max_degree_two
    (hexcess : Fintype.card V + 7 ≤ 2 * G.edgeFinset.card)
    (hno : ∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 1 → (touching G T).card ≤ 5)
    (hdegree : ∀ v, G.degree v ≤ 2) : False := by
  let S := (univ : Finset V).filter fun v => G.degree v = 2
  have hS : 7 ≤ S.card := by
    have hle (v : V) : G.degree v ≤ 1 + (if G.degree v = 2 then 1 else 0) := by
      have := hdegree v
      split_ifs <;> omega
    have hsum := sum_le_sum (s := univ) (fun v _ => hle v)
    rw [G.sum_degrees_eq_twice_card_edges, sum_add_distrib] at hsum
    simp only [sum_const, smul_eq_mul, mul_one, card_univ, sum_boole] at hsum
    change 2 * G.edgeFinset.card ≤ Fintype.card V + S.card at hsum
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  have hca (v : V) : (closedNeighbors G v).card ≤ 3 := by
    rw [card_closedNeighbors]
    have := hdegree v
    omega
  obtain ⟨b, hb, hba⟩ := exists_mem_notMem_of_card_lt_card
    (show (closedNeighbors G a).card < S.card by have := hca a; omega)
  obtain ⟨c, hc, hcout⟩ := exists_mem_notMem_of_card_lt_card
    (show (closedNeighbors G a ∪ closedNeighbors G b).card < S.card by
      have := card_union_le (closedNeighbors G a) (closedNeighbors G b)
      have := hca a
      have := hca b
      omega)
  have ⟨hab, hnab⟩ := outside_closedNeighbors G hba
  have ⟨hac, hnac⟩ := outside_closedNeighbors G (fun h => hcout (mem_union_left _ h))
  have ⟨hbc, hnbc⟩ := outside_closedNeighbors G (fun h => hcout (mem_union_right _ h))
  have hsum := degree_sum_of_no_triple G hno hab hac hbc hnac hnbc
  rw [ite_eq_right hnab, (mem_filter.mp ha).2, (mem_filter.mp hb).2,
    (mem_filter.mp hc).2] at hsum
  omega

/-- With at least ten edges and the indicated order bounds, some triple
spans at most one edge and touches at least six. -/
private theorem exists_triple_of_degree_excess
    (hlarge : 10 ≤ G.edgeFinset.card)
    (hsparse : G.edgeFinset.card + 3 ≤ Fintype.card V)
    (hexcess : Fintype.card V + 7 ≤ 2 * G.edgeFinset.card) :
    ∃ T : Finset V, T.card = 3 ∧ (internal G T).card ≤ 1 ∧ 6 ≤ (touching G T).card := by
  by_contra! h
  have hno (T : Finset V) (hT : T.card = 3) (hI : (internal G T).card ≤ 1) :
      (touching G T).card ≤ 5 := by
    have := h T hT hI
    omega
  obtain ⟨hdegree, hpair⟩ := degree_bounds_of_no_triple G hsparse hlarge hno
  have hthree := degree_le_three_of_no_triple G hlarge hno hdegree hpair
  apply no_max_degree_two G hexcess hno
  intro a
  by_contra! ha
  have := hthree a
  exact no_degree_three G hlarge hexcess hno hthree hpair (a := a) (by omega)

end

open scoped Classical

variable {n k : ℕ}

/-- A larger selection would leave an active triple with too few disjoint omissions. -/
private theorem mutual_upper (hn : k + 9 ≤ n) (hn' : n ≤ 2 * k + 5)
    {X : Finset (Edge n)}
    (hX : TripleFeasible X 2 (commonNeighborCount n - (k + 1))) :
    X.card ≤ n.choose 2 - k - 7 := by
  have hbudget := budget_six_le (show k + 6 ≤ n by omega)
  have hchoose := choose_ge_pred (n := n) (by omega)
  by_contra! hlarge
  obtain ⟨Y, hY, hfeasible⟩ := thin_to_omissions_of_budget (m := k + 6)
    hbudget (by omega) X hX (by omega)
  have hG : (omittedGraph Y).edgeFinset.card = k + 6 := (omitted_card Y).trans hY
  obtain ⟨T, hT, hin, htouch⟩ := exists_triple_of_degree_excess (omittedGraph Y)
    (by omega) (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
  have hcount := (omissionFeasible_iff_touching Y).mp hfeasible T hT (by omega)
  omega

/-- The mutual visibility maximum on the small-fault interval. -/
theorem mutual_small_fault_exact (k n : ℕ)
    (hn : k + 9 ≤ n) (hn' : n ≤ 2 * k + 5) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), X.card = q ∧ MutualShortest X k}
      (n.choose 2 - k - 7) := by
  have hbudget := budget_six_le (show k + 6 ≤ n by omega)
  obtain ⟨X, hCard, hX⟩ := path_attainment hn
  refine ⟨⟨X, hCard, (mutual_shortest_bridge X hbudget).mpr ?_⟩, ?_⟩
  · exact fun T hT _ => hX T hT (Nat.zero_le _)
  · rintro q ⟨Y, rfl, hY⟩
    exact mutual_upper hn hn' ((mutual_shortest_bridge Y hbudget).mp hY)

/-- The outer visibility maximum on the small-fault interval. -/
theorem outer_small_fault_exact (k n : ℕ)
    (hn : k + 9 ≤ n) (hn' : n ≤ 2 * k + 5) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), X.card = q ∧ OuterShortest X k}
      (n.choose 2 - k - 7) := by
  have hbudget := budget_six_le (show k + 6 ≤ n by omega)
  obtain ⟨X, hCard, hX⟩ := path_attainment hn
  refine ⟨⟨X, hCard, (outer_shortest_bridge X hbudget).mpr ?_⟩, ?_⟩
  · exact fun T hT _ => hX T hT (Nat.zero_le _)
  · rintro q ⟨Y, rfl, hY⟩
    have h := (outer_shortest_bridge Y hbudget).mp hY
    exact mutual_upper hn hn' (fun T hT hact => h T hT (by omega))

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.SmallFault
