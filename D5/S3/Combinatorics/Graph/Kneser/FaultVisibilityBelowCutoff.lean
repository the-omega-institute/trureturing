/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityBelowCutoff
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact mutual and outer Kneser visibility in the selected order range. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Omega original.

In the specified range below Cicerone's order cutoff, the graph of omitted
pairs supplies an upper bound by degree counting. Omitting consecutive pairs
of ground vertices attains both maxima through the original shortest-path
predicates.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

open Finset
open scoped BigOperators

namespace DegreeTriple

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edges with at least one endpoint in the set. -/
def touching (T : Finset V) : Finset (Sym2 V) :=
  T.biUnion (fun v => G.incidenceFinset v)

private theorem mem_touching {T : Finset V} {e : Sym2 V} :
    e ∈ touching G T ↔ e ∈ G.edgeFinset ∧ ¬Disjoint e.toFinset T := by
  simp only [touching, Finset.mem_biUnion, G.incidenceFinset_eq_filter, Finset.mem_filter,
    Finset.not_disjoint_iff, Sym2.mem_toFinset]
  constructor
  · rintro ⟨v, hv, he, hve⟩
    exact ⟨he, v, hve, hv⟩
  · rintro ⟨he, v, hve, hv⟩
    exact ⟨v, hv, he, hve⟩

/-- Edges with both endpoints in the set. -/
def internal (T : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ T

private theorem incidence_inter (a b : V) (hab : a ≠ b) :
    G.incidenceFinset a ∩ G.incidenceFinset b =
      if G.Adj a b then {s(a, b)} else ∅ := by
  apply Finset.coe_injective
  split_ifs with h
  · simpa only [Finset.coe_inter, G.coe_incidenceFinset, Finset.coe_singleton] using
      G.incidenceSet_inter_incidenceSet_of_adj h
  · simpa only [Finset.coe_inter, G.coe_incidenceFinset, Finset.coe_empty] using
      G.incidenceSet_inter_incidenceSet_of_not_adj h hab

theorem internal_triple_card {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (internal G {a, b, c}).card =
      (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
        (if G.Adj b c then 1 else 0) := by
  have hshape : internal G {a, b, c} =
      (({s(a,b), s(a,c), s(b,c)} : Finset (Sym2 V)).filter (· ∈ G.edgeFinset)) := by
    ext z
    induction z using Sym2.inductionOn with
    | _ x y =>
      simp only [internal, mem_filter, SimpleGraph.mem_edgeFinset, Sym2.toFinset_mk_eq,
        insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨hxy, hx, hy⟩
        refine ⟨?_, hxy⟩
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first | exact (G.irrefl hxy).elim | tauto
      · rintro ⟨h, hxy⟩
        exact ⟨hxy, by aesop, by aesop⟩
  have h₁ : s(a,b) ≠ s(a,c) := by simp [hbc, hac]
  have h₂ : s(a,b) ≠ s(b,c) := by simp [hab, hac]
  have h₃ : s(a,c) ≠ s(b,c) := by simp [hab, hac]
  rw [hshape]
  simp only [filter_insert, filter_singleton, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  split_ifs <;> simp [h₁, h₂, h₃]

/-- Each internal edge is counted twice by the three degrees. -/
theorem touching_add_internal {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (touching G {a, b, c}).card + (internal G {a, b, c}).card =
      G.degree a + G.degree b + G.degree c := by
  let I := G.incidenceFinset
  have hp (x y : V) (hxy : x ≠ y) :
      (I x ∩ I y).card = if G.Adj x y then 1 else 0 := by
    rw [incidence_inter G x y hxy]
    split_ifs <;> simp
  have hdis : Disjoint (I a ∩ I c) (I b ∩ I c) := by
    rw [incidence_inter G a c hac, incidence_inter G b c hbc]
    split_ifs <;> simp [hab, hac]
  have habCount := card_union_add_card_inter (I a) (I b)
  rw [hp a b hab, G.card_incidenceFinset_eq_degree, G.card_incidenceFinset_eq_degree]
    at habCount
  have hcCount := card_union_add_card_inter (I a ∪ I b) (I c)
  rw [union_inter_distrib_right, card_union_of_disjoint hdis, hp a c hac, hp b c hbc,
    G.card_incidenceFinset_eq_degree] at hcCount
  have hshape : touching G {a, b, c} = (I a ∪ I b) ∪ I c := by
    simp [touching, I, union_assoc]
  rw [hshape, internal_triple_card G hab hac hbc]
  omega

theorem touching_triple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hna : ¬G.Adj a c) (hnb : ¬G.Adj b c) :
    (touching G {a, b, c}).card + (if G.Adj a b then 1 else 0) =
      G.degree a + G.degree b + G.degree c := by
  have hin := internal_triple_card G hab hac hbc
  simp only [ite_eq_right hna, ite_eq_right hnb, Nat.add_zero] at hin
  rw [← hin]
  exact touching_add_internal G hab hac hbc

theorem internal_triple_le_one {a b c : V} (hna : ¬G.Adj a c) (hnb : ¬G.Adj b c) :
    (internal G {a, b, c}).card ≤ 1 := by
  calc
    _ ≤ ({s(a, b)} : Finset (Sym2 V)).card := by
      apply Finset.card_le_card
      intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [internal, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.toFinset_mk_eq]
        rintro ⟨hxy, hsub⟩
        change G.Adj x y at hxy
        have hx : x ∈ ({a, b, c} : Finset V) := hsub (by simp)
        have hy : y ∈ ({a, b, c} : Finset V) := hsub (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first
          | exact rfl
          | exact Sym2.eq_swap
          | exact (G.irrefl hxy).elim
          | exact (hna hxy).elim
          | exact (hnb hxy).elim
          | exact (hna hxy.symm).elim
          | exact (hnb hxy.symm).elim
    _ = 1 := Finset.card_singleton _

def closedNeighbors (v : V) : Finset V :=
  insert v (G.neighborFinset v)

theorem card_closedNeighbors (v : V) :
    (closedNeighbors G v).card = G.degree v + 1 := by
  rw [closedNeighbors, Finset.card_insert_of_notMem, G.card_neighborFinset_eq_degree]
  simp

theorem outside_closedNeighbors {a b : V} (h : b ∉ closedNeighbors G a) :
    a ≠ b ∧ ¬G.Adj a b := by
  simpa [closedNeighbors, eq_comm, not_or] using h

/-- If every triple spanning at most one edge meets at most five edges, the degree
sum of a triple with its third vertex adjacent to neither of the first two is at
most five plus the indicator of the first edge. Under the sparsity hypothesis,
every vertex has degree at most five. -/
theorem degree_bounds_of_no_triple
    (hno : ∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 1 → (touching G T).card ≤ 5) :
    (∀ {a b c : V}, a ≠ b → a ≠ c → b ≠ c → ¬G.Adj a c → ¬G.Adj b c →
      G.degree a + G.degree b + G.degree c ≤ 5 + (if G.Adj a b then 1 else 0)) ∧
    (G.edgeFinset.card + 3 ≤ Fintype.card V → ∀ v, G.degree v ≤ 5) := by
  have htriple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hnac : ¬G.Adj a c) (hnbc : ¬G.Adj b c) :
      G.degree a + G.degree b + G.degree c ≤ 5 + (if G.Adj a b then 1 else 0) := by
    rw [← touching_triple G hab hac hbc hnac hnbc]
    exact Nat.add_le_add_right
      (hno {a, b, c} (by simp [hab, hac, hbc]) (internal_triple_le_one G hnac hnbc)) _
  refine ⟨htriple, ?_⟩
  intro hsparse v
  have hv := G.degree_le_card_edgeFinset v
  let S := (Finset.univ : Finset V) \ closedNeighbors G v
  have hS : 1 < S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      card_closedNeighbors G v]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
  have ⟨hva, hnva⟩ := outside_closedNeighbors G (Finset.mem_sdiff.mp ha).2
  have ⟨hvb, hnvb⟩ := outside_closedNeighbors G (Finset.mem_sdiff.mp hb).2
  have hbound := htriple hab hva.symm hvb.symm
    (fun h => hnva h.symm) (fun h => hnvb h.symm)
  have hindicator : (if G.Adj a b then 1 else 0) ≤ G.degree a := by
    split_ifs with hadj
    · rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hadj⟩
    · exact Nat.zero_le _
  omega

private theorem exists_pos_outside_pair
    (hlarge : 66 ≤ G.edgeFinset.card) (hdegree : ∀ v, G.degree v ≤ 5) (a b : V) :
    ∃ c, 0 < G.degree c ∧ c ∉ closedNeighbors G a ∧ c ∉ closedNeighbors G b := by
  let C := closedNeighbors G a ∪ closedNeighbors G b
  have hC : C.card ≤ 12 := by
    have hc := Finset.card_union_le (closedNeighbors G a) (closedNeighbors G b)
    rw [card_closedNeighbors G a, card_closedNeighbors G b] at hc
    have ha := hdegree a
    have hb := hdegree b
    change C.card ≤ _ at hc
    omega
  have htouch : (touching G C).card ≤ 60 := calc
    _ ≤ ∑ v ∈ C, (G.incidenceFinset v).card := Finset.card_biUnion_le
    _ = ∑ v ∈ C, G.degree v := by simp
    _ ≤ ∑ _ ∈ C, 5 := Finset.sum_le_sum (fun v _ => hdegree v)
    _ = C.card * 5 := by simp
    _ ≤ 60 := by omega
  obtain ⟨e, he, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (touching G C).card < G.edgeFinset.card by omega)
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hx : s(x, y) ∈ G.incidenceFinset x :=
      SimpleGraph.mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_left_iff.mpr
        (SimpleGraph.mem_edgeFinset.mp he))
    have hxpos : 0 < G.degree x := by
      rw [← G.card_incidenceFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, hx⟩
    have hxout : x ∉ C := by
      intro hxC
      exact hnot ((mem_touching G).mpr ⟨he, Finset.not_disjoint_iff.mpr
        ⟨x, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y), hxC⟩⟩)
    exact ⟨x, hxpos, fun h => hxout (Finset.mem_union_left _ h),
      fun h => hxout (Finset.mem_union_right _ h)⟩

/-- A graph of maximum degree at most two and with excess degree has a triple
spanning no edges and meeting exactly six edges. -/
theorem exists_triple_of_max_degree_two
    (hdegree2 : ∀ v, G.degree v ≤ 2)
    (hexcess : Fintype.card V + 7 ≤ 2 * G.edgeFinset.card) :
    ∃ T : Finset V, T.card = 3 ∧ (internal G T).card = 0 ∧ (touching G T).card = 6 := by
  let S := (Finset.univ : Finset V).filter fun v => G.degree v = 2
  have hS : 7 ≤ S.card := by
    have hle (v : V) : G.degree v ≤ 1 + (if G.degree v = 2 then 1 else 0) := by
      have := hdegree2 v
      split_ifs <;> omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hle v)
    rw [G.sum_degrees_eq_twice_card_edges, Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      Finset.sum_boole] at hsum
    change 2 * G.edgeFinset.card ≤ Fintype.card V + S.card at hsum
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hca (v : V) : (closedNeighbors G v).card ≤ 3 := by
    rw [card_closedNeighbors]
    have := hdegree2 v
    omega
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (closedNeighbors G a).card < S.card by have := hca a; omega)
  obtain ⟨c, hc, hcout⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (closedNeighbors G a ∪ closedNeighbors G b).card < S.card by
      have := Finset.card_union_le (closedNeighbors G a) (closedNeighbors G b)
      have := hca a
      have := hca b
      omega)
  have ⟨hab, hnab⟩ := outside_closedNeighbors G hba
  have ⟨hac, hnac⟩ := outside_closedNeighbors G (fun h => hcout (Finset.mem_union_left _ h))
  have ⟨hbc, hnbc⟩ := outside_closedNeighbors G (fun h => hcout (Finset.mem_union_right _ h))
  refine ⟨{a, b, c}, by simp [hab, hac, hbc], ?_, ?_⟩
  · simp [internal_triple_card G hab hac hbc, hnab, hnac, hnbc]
  · simpa only [ite_eq_right hnab, Nat.add_zero, (Finset.mem_filter.mp ha).2,
      (Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hc).2] using
      touching_triple G hab hac hbc hnac hnbc

/-- A sufficiently sparse graph with enough edges and excess degree has a triple
spanning at most one edge and meeting at least six edges. -/
private theorem exists_triple_of_degree_excess
    (hlarge : 66 ≤ G.edgeFinset.card)
    (hsparse : G.edgeFinset.card + 3 ≤ Fintype.card V)
    (hexcess : Fintype.card V + 7 ≤ 2 * G.edgeFinset.card) :
    ∃ T : Finset V, T.card = 3 ∧ (internal G T).card ≤ 1 ∧ 6 ≤ (touching G T).card := by
  by_contra! h
  have hno (T : Finset V) (hT : T.card = 3) (hI : (internal G T).card ≤ 1) :
      (touching G T).card ≤ 5 := by
    have := h T hT hI
    omega
  obtain ⟨htriple, hmax⟩ := degree_bounds_of_no_triple G hno
  have hdegree := hmax hsparse
  have hdegree3 (a : V) : G.degree a ≤ 3 := by
    obtain ⟨b, hbp, hba, _⟩ := exists_pos_outside_pair G hlarge hdegree a a
    obtain ⟨c, hcp, hca, hcb⟩ := exists_pos_outside_pair G hlarge hdegree a b
    have ⟨hab, hnab⟩ := outside_closedNeighbors G hba
    have ⟨hac, hnac⟩ := outside_closedNeighbors G hca
    have ⟨hbc, hnbc⟩ := outside_closedNeighbors G hcb
    have hsum := htriple hab hac hbc hnac hnbc
    rw [ite_eq_right hnab] at hsum
    omega
  have hshake := G.sum_degrees_eq_twice_card_edges
  by_cases hthree : ∃ a, G.degree a = 3
  · obtain ⟨a, ha⟩ := hthree
    have hfloor (b : V) (hab : a ≠ b) :
        G.degree b ≤ 1 + (if b ∈ G.neighborFinset a then 1 else 0) := by
      obtain ⟨c, hcp, hca, hcb⟩ := exists_pos_outside_pair G hlarge hdegree a b
      have ⟨hac, hnac⟩ := outside_closedNeighbors G hca
      have ⟨hbc, hnbc⟩ := outside_closedNeighbors G hcb
      have hsum := htriple hab hac hbc hnac hnbc
      simpa only [G.mem_neighborFinset a b] using
        (show G.degree b ≤ 1 + (if G.Adj a b then 1 else 0) by omega)
    have hle (b : V) : G.degree b ≤
        1 + (if b ∈ G.neighborFinset a then 1 else 0) + (if b = a then 2 else 0) := by
      by_cases hba : b = a
      · subst b
        simp [ha]
      · rw [ite_eq_right hba, Nat.add_zero]
        exact hfloor b (Ne.symm hba)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hle b)
    rw [hshake, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, G.card_neighborFinset_eq_degree] at hsum
    rw [ha] at hsum
    omega
  · push Not at hthree
    have hdegree2 (v : V) : G.degree v ≤ 2 := by
      have := hthree v
      have := hdegree3 v
      omega
    obtain ⟨T, hT, hI, htouch⟩ := exists_triple_of_max_degree_two G hdegree2 hexcess
    have := h T hT (hI.trans_le (Nat.zero_le 1))
    omega

/-- The triple witness at the specified orders and omitted edge count. -/
private theorem exists_triple_meeting_six {k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hk : 60 ≤ k) (hn : k + 9 ≤ n) (hn' : n ≤ 2 * k + 5)
    (hEdges : G.edgeFinset.card = k + 6) :
    ∃ T : Finset (Fin n), T.card = 3 ∧ (internal G T).card ≤ 1 ∧ 6 ≤ (touching G T).card := by
  apply exists_triple_of_degree_excess G
  · omega
  · simp only [Fintype.card_fin]
    omega
  · simp only [Fintype.card_fin]
    omega

end DegreeTriple

open scoped Classical

noncomputable section

variable {n k : ℕ}

theorem card_all_pairs : (univ : Finset (Edge n)).card = n.choose 2 := by
  have h : pairs (univ : Finset (Fin n)) = univ := by
    ext e
    simp
  simpa only [h, card_univ, Fintype.card_fin] using card_pairs (univ : Finset (Fin n))

private theorem fault_budget (hn : k + 9 ≤ n) :
    k + 1 + (commonNeighborCount n - (k + 1)) = commonNeighborCount n := by
  apply Nat.add_sub_of_le
  unfold commonNeighborCount
  have hstep : n - 3 = (n - 4) + 1 := by omega
  rw [hstep, Nat.choose_succ_succ, Nat.choose_one_right]
  omega

theorem residual_complement_count (Y : Finset (Edge n)) {T : Finset (Fin n)}
    (hT : T.card = 3) :
    (residual (univ \ Y) T).card + (residual Y T).card = commonNeighborCount n := by
  let P := pairs (univ \ T)
  have hP (e : Edge n) : e ∈ P ↔ Disjoint e.val T := by
    simp only [P, mem_pairs, Finset.subset_iff, mem_sdiff, mem_univ, true_and,
      Finset.disjoint_left]
  have hsel : P \ Y = residual (univ \ Y) T := by
    ext e
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, hP, and_comm]
  have homit : P ∩ Y = residual Y T := by
    ext e
    simp only [mem_inter, mem_filter, hP, and_comm]
  have hcount : P.card = commonNeighborCount n := by
    dsimp only [P]
    rw [card_pairs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hT]
    rfl
  simpa only [hsel, homit, hcount] using card_sdiff_add_card_inter P Y

def omittedGraph (Y : Finset (Edge n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {z | ∃ e ∈ Y, z.toFinset = e.val}

theorem omitted_mem (Y : Finset (Edge n)) (z : Sym2 (Fin n)) :
    z ∈ (omittedGraph Y).edgeFinset ↔ ∃ e ∈ Y, z.toFinset = e.val := by
  rw [SimpleGraph.mem_edgeFinset, omittedGraph, SimpleGraph.edgeSet_fromEdgeSet]
  refine ⟨And.left, ?_⟩
  rintro ⟨e, he, hz⟩
  refine ⟨⟨e, he, hz⟩, ?_⟩
  intro hd
  have hc := Sym2.card_toFinset_of_isDiag z hd
  rw [hz, e.property] at hc
  exact (by decide : (2 : ℕ) ≠ 1) hc

/-- The omitted edges and their ground pairs have the same endpoints. -/
private def omittedEquiv (Y : Finset (Edge n)) : (omittedGraph Y).edgeFinset ≃ Y :=
  Equiv.ofBijective
    (fun z =>
      ⟨⟨z.val.toFinset, (omittedGraph Y).card_toFinset_mem_edgeFinset z⟩, by
        obtain ⟨e, he, hz⟩ := (omitted_mem Y z.val).mp z.property
        exact (Subtype.ext hz : (⟨z.val.toFinset, _⟩ : Edge n) = e) ▸ he⟩)
    ⟨by
      intro z w h
      have hz : z.val.toFinset = w.val.toFinset :=
        congrArg (fun e : ↥Y => e.val.val) h
      apply Subtype.ext
      exact Sym2.ext (fun v => by simp only [← Sym2.mem_toFinset, hz]),
    by
      intro e
      obtain ⟨a, b, _, hab⟩ := card_eq_two.mp e.val.property
      have hz : s(a, b).toFinset = e.val.val := Sym2.toFinset_mk_eq.trans hab.symm
      exact ⟨⟨s(a, b), (omitted_mem Y _).mpr ⟨e.val, e.property, hz⟩⟩,
        Subtype.ext (Subtype.ext hz)⟩⟩

private theorem card_omitted_filter (Y : Finset (Edge n)) (P : Finset (Fin n) → Prop)
    [DecidablePred P] :
    ((omittedGraph Y).edgeFinset.filter (fun z => P z.toFinset)).card =
      (Y.filter fun e => P e.val).card := by
  let e := omittedEquiv Y
  apply card_bij (fun z hz => (e ⟨z, (mem_filter.mp hz).1⟩).val)
  · intro z hz
    exact mem_filter.mpr ⟨(e ⟨z, (mem_filter.mp hz).1⟩).property, (mem_filter.mp hz).2⟩
  · intro z hz w hw h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · intro y hy
    let z := e.symm ⟨y, (mem_filter.mp hy).1⟩
    have h : (e z).val = y := congrArg Subtype.val (e.apply_symm_apply _)
    have hv : z.val.toFinset = y.val := congrArg Subtype.val h
    exact ⟨z.val, mem_filter.mpr ⟨z.property, hv ▸ (mem_filter.mp hy).2⟩, h⟩

theorem omitted_degree (Y : Finset (Edge n)) (v : Fin n) :
    (omittedGraph Y).degree v = (Y.filter (fun e => v ∈ e.val)).card := by
  rw [← (omittedGraph Y).card_incidenceFinset_eq_degree,
    (omittedGraph Y).incidenceFinset_eq_filter]
  simp_rw [← Sym2.mem_toFinset]
  exact card_omitted_filter Y (fun T => v ∈ T)

theorem omitted_internal (Y : Finset (Edge n)) (T : Finset (Fin n)) :
    (DegreeTriple.internal (omittedGraph Y) T).card = (Y ∩ pairs T).card := by
  rw [DegreeTriple.internal, card_omitted_filter Y (fun S => S ⊆ T)]
  congr 1
  ext e
  simp [mem_pairs]

theorem omitted_card (Y : Finset (Edge n)) :
    (omittedGraph Y).edgeFinset.card = Y.card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (omittedEquiv Y)

private theorem active_of_internal_le_one (Y : Finset (Edge n)) {T : Finset (Fin n)}
    (hT : T.card = 3) (hI : (DegreeTriple.internal (omittedGraph Y) T).card ≤ 1) :
    2 ≤ ((univ \ Y).filter fun e => e.val ⊆ T).card := by
  have hcount : (pairs T).card = 3 := by rw [card_pairs, hT]; decide
  have hsel : pairs T \ Y = (univ \ Y).filter (fun e => e.val ⊆ T) := by
    ext e
    simp only [mem_sdiff, mem_pairs, mem_filter, mem_univ, true_and, and_comm]
  have homit : pairs T ∩ Y = Y.filter (fun e => e.val ⊆ T) := by
    ext e
    simp only [mem_inter, mem_pairs, mem_filter, and_comm]
  have h := card_sdiff_add_card_inter (pairs T) Y
  rw [hsel, homit, hcount, ← card_omitted_filter Y (fun S => S ⊆ T)] at h
  change _ + (DegreeTriple.internal (omittedGraph Y) T).card = _ at h
  omega

theorem touching_count (Y : Finset (Edge n)) (T : Finset (Fin n)) :
    (DegreeTriple.touching (omittedGraph Y) T).card + (residual Y T).card = Y.card := by
  have htouch : DegreeTriple.touching (omittedGraph Y) T =
      (omittedGraph Y).edgeFinset.filter (fun z => ¬ Disjoint z.toFinset T) := by
    ext z
    rw [DegreeTriple.mem_touching, mem_filter]
  rw [htouch, card_omitted_filter Y (fun S => ¬ Disjoint S T), Nat.add_comm]
  exact card_filter_add_card_filter_not _

private theorem mutual_upper (hk : 60 ≤ k) (hn : k + 9 ≤ n) (hn' : n ≤ 2 * k + 5)
    {X : Finset (Edge n)}
    (hX : TripleFeasible X 2 (commonNeighborCount n - (k + 1))) :
    X.card ≤ n.choose 2 - k - 7 := by
  by_contra! hlarge
  -- Thin the selection to exactly the size that omits k + 6 pairs.
  have hsubset := card_le_card (subset_univ X)
  rw [card_all_pairs] at hsubset
  have hchoose : k + 6 ≤ n.choose 2 := by
    have hnstep : n = (n - 1) + 1 := by omega
    calc
      k + 6 ≤ n - 1 := by omega
      _ ≤ n.choose 2 := by
        conv_rhs => rw [hnstep, Nat.choose_succ_succ, Nat.choose_one_right]
        exact Nat.le_add_right _ _
  obtain ⟨Z, hZX, hZcard⟩ := exists_subset_card_eq
    (show n.choose 2 - (k + 6) ≤ X.card by omega)
  let Y := univ \ Z
  have hY : Y.card = k + 6 := by
    dsimp only [Y]
    rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hZcard]
    omega
  have hZ : univ \ Y = Z := by ext e; simp [Y]
  have hG : (omittedGraph Y).edgeFinset.card = k + 6 := by
    simpa only [Fintype.card_coe, hY] using Fintype.card_congr (omittedEquiv Y)
  obtain ⟨T, hT, hin, htouch⟩ := DegreeTriple.exists_triple_meeting_six
    (omittedGraph Y) hk hn hn' hG
  have hact := active_of_internal_le_one Y hT hin
  rw [hZ] at hact
  have hZX' : Z.filter (fun e => e.val ⊆ T) ⊆ X.filter (fun e => e.val ⊆ T) :=
    filter_subset_filter _ hZX
  have hres := hX T hT (hact.trans (card_le_card hZX'))
  have hmono : residual Z T ⊆ residual X T := filter_subset_filter _ hZX
  have hresZ := (card_le_card hmono).trans hres
  have htot := residual_complement_count Y hT
  rw [hZ] at htot
  have ht := touching_count Y T
  have hbudget := fault_budget hn
  omega

private def pathEdge {m : ℕ} (hn : m + 1 ≤ n) (i : Fin m) : Edge n :=
  ⟨{⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩}, by
    rw [card_insert_of_notMem, card_singleton]
    simp [Fin.ext_iff]⟩

private theorem pathEdge_mem {m : ℕ} (hn : m + 1 ≤ n) (i : Fin m) (v : Fin n) :
    v ∈ (pathEdge hn i).val ↔ v.val = i.val ∨ v.val = i.val + 1 := by
  simp [pathEdge, Fin.ext_iff]

private def pathEdgeEmbedding {m : ℕ} (hn : m + 1 ≤ n) : Fin m ↪ Edge n :=
  ⟨pathEdge hn, by
    intro i j hij
    have hi : (⟨i.val, by omega⟩ : Fin n) ∈ (pathEdge hn j).val := by
      rw [← hij]
      exact (pathEdge_mem hn i _).mpr (Or.inl rfl)
    have hj : (⟨j.val, by omega⟩ : Fin n) ∈ (pathEdge hn i).val := by
      rw [hij]
      exact (pathEdge_mem hn j _).mpr (Or.inl rfl)
    have hi' := (pathEdge_mem hn j _).mp hi
    have hj' := (pathEdge_mem hn i _).mp hj
    apply Fin.ext
    dsimp only at hi' hj'
    omega⟩

theorem path_attainment (hn : k + 9 ≤ n) :
    ∃ X : Finset (Edge n), X.card = n.choose 2 - k - 7 ∧
      TripleFeasible X 0 (commonNeighborCount n - (k + 1)) := by
  -- Omit the consecutive pairs on the first k + 8 ground vertices.
  let f : Fin (k + 7) ↪ Edge n := pathEdgeEmbedding (by omega)
  let Y : Finset (Edge n) := univ.map f
  have hY : Y.card = k + 7 := by simp [Y]
  refine ⟨univ \ Y, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hY]
    omega
  intro T hT _
  let incident (v : Fin n) := Y.filter (fun e => v ∈ e.val)
  have hdeg (v : Fin n) : (incident v).card ≤ 2 := by
    let I := (univ : Finset (Fin (k + 7))).filter (fun i => v ∈ (f i).val)
    have heq : incident v = I.map f := by
      dsimp only [incident, Y]
      rw [filter_map]
      rfl
    rw [heq, card_map, ← card_image_of_injective I Fin.val_injective]
    refine (card_le_card (t := {v.val, v.val - 1}) ?_).trans card_le_two
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hv : v ∈ (pathEdge (by omega : (k + 7) + 1 ≤ n) i).val := (mem_filter.mp hi).2
    have hval := (pathEdge_mem _ _ _).mp hv
    simp only [mem_insert, mem_singleton]
    omega
  have ht : T.biUnion incident = Y.filter (fun e => ¬ Disjoint e.val T) := by
    ext e
    simp only [mem_biUnion, incident, mem_filter, Finset.not_disjoint_iff]
    tauto
  have hmeet : (T.biUnion incident).card ≤ 6 := calc
    _ ≤ ∑ v ∈ T, (incident v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ T, 2 := sum_le_sum (fun v _ => hdeg v)
    _ = 6 := by simp [hT]
  rw [ht] at hmeet
  have hc := card_filter_add_card_filter_not (s := Y) (fun e => Disjoint e.val T)
  have htot := residual_complement_count Y hT
  have hbudget := fault_budget hn
  change (residual (univ \ Y) T).card ≤ _
  change (residual Y T).card + _ = _ at hc
  omega

/-- The mutual visibility maximum at the specified orders below Cicerone's cutoff. -/
theorem mutual_below_cutoff_exact (k n : ℕ) (hk : 60 ≤ k) (hn : k + 9 ≤ n)
    (hn' : n ≤ 2 * k + 5) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), X.card = q ∧ MutualShortest X k}
      (n.choose 2 - k - 7) := by
  have hbudget := fault_budget hn
  obtain ⟨X, hCard, hX⟩ := path_attainment hn
  refine ⟨⟨X, hCard, (mutual_shortest_bridge X hbudget).mpr ?_⟩, ?_⟩
  · exact fun T hT _ => hX T hT (Nat.zero_le _)
  · rintro q ⟨Y, rfl, hY⟩
    exact mutual_upper hk hn hn' ((mutual_shortest_bridge Y hbudget).mp hY)

/-- The outer visibility maximum at the specified orders below Cicerone's cutoff. -/
theorem outer_below_cutoff_exact (k n : ℕ) (hk : 60 ≤ k) (hn : k + 9 ≤ n)
    (hn' : n ≤ 2 * k + 5) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), X.card = q ∧ OuterShortest X k}
      (n.choose 2 - k - 7) := by
  have hbudget := fault_budget hn
  obtain ⟨X, hCard, hX⟩ := path_attainment hn
  refine ⟨⟨X, hCard, (outer_shortest_bridge X hbudget).mpr ?_⟩, ?_⟩
  · exact fun T hT _ => hX T hT (Nat.zero_le _)
  · rintro q ⟨Y, rfl, hY⟩
    have h := (outer_shortest_bridge Y hbudget).mp hY
    exact mutual_upper hk hn hn' (fun T hT hact => h T hT (by omega))

end

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
