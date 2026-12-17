/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityVariableDegree/UpperBound
   generality: G
   mirror-B: none(waiver:shared-proof-for-variable-degree-and-post-subcubic-outer-Kneser-visibility)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Shared active-triple bounds for outer Kneser visibility. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityInterval

/-!
The variable-degree and post-subcubic intervals use the same cap proofs.
The proof scripts resolve hypotheses and private lemmas in the invoking theorem scope,
so each interval can use its own minimum-degree hypothesis.
-/

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.VariableDegree.UpperBound

open Finset DegreeTriple
open scoped BigOperators

scoped macro "prove_max_degree_touch_cap" : tactic =>
  set_option hygiene false in `(tactic| {
  by_contra! hlarge
  have hcrude := maxDegree_le_touchCap G (by omega) hnotComplete hcap
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hvmax⟩ := G.exists_maximal_degree_vertex
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show d + r ≤ G.maxDegree by omega)
  have hv : G.degree v = d + a + r := by omega
  have hapos : 0 < a := by omega
  have ha₂d : a ≤ 2 * d := by omega
  let A := closedNeighbors G v
  let B := (univ : Finset V) \ A
  let S := ∑ x ∈ B, G.degree x
  have hA : A.card = G.degree v + 1 := card_closedNeighbors G v
  have hsplit : B.card + A.card = Fintype.card V := by
    simpa only [card_univ] using card_sdiff_add_card_eq_card (subset_univ A)
  have ht : 3 ≤ B.card := by omega
  have hout (x : V) (hx : x ∈ B) : x ∉ closedNeighbors G v := (mem_sdiff.mp hx).2
  have hpair (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) (hxy : x ≠ y) :
      G.degree x + G.degree y ≤ 2 * d - a + (if G.Adj x y then 1 else 0) := by
    have h := degree_add_degree_le_of_outside_closedNeighbors G hcap (hout x hx) (hout y hy) hxy
    omega
  have hsum := sum_sdiff (f := fun x => G.degree x) (subset_univ A)
  change S + (∑ x ∈ A, G.degree x) = _ at hsum
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have hAsum : (∑ x ∈ A, G.degree x) ≤ A.card * (d + a + r) := calc
    _ ≤ ∑ _x ∈ A, (d + a + r) := by
      apply sum_le_sum
      intro x _
      have := G.degree_le_maxDegree x
      omega
    _ = A.card * (d + a + r) := by simp
  have hdense' : d * Fintype.card V ≤ A.card * (d + a + r) + S := by
    rw [← hsum] at hdense
    omega
  rcases eq_or_lt_of_le (show 1 ≤ a by omega) with ha_one | ha_gt_one
  · subst a
    have hs : S ≤ B.card * (d - 1) + (d + 1) :=
      sum_degree_le_of_pair_cap_at_one G B (by omega) (by omega) hpair
    have hs' := Nat.add_le_add_right hs B.card
    rw [add_right_comm, ← Nat.mul_succ, show (d - 1).succ = d by omega] at hs'
    rw [← hsplit] at hdense'
    have horder : B.card + A.card ≤ A.card * (r + 2) + (d + 1) := by
      nlinarith only [hdense', hs']
    have hle := Nat.mul_le_mul (show A.card ≤ d + 4 by omega) (show r + 2 ≤ 4 by omega)
    omega
  by_cases hmiddle : a ≤ d + 2
  · have hs := twice_sum_degree_le_of_pair_cap G B ht hpair
    have hcard : B.card = Fintype.card V - A.card := by omega
    rw [hcard] at hs
    have := order_le_of_middle_excess (a := a) (k := 2 * d - a)
      (by omega) hmiddle hr (by omega) (by omega) hdense' hs (by omega)
    omega
  · have := order_le_of_large_excess G (by omega : 2 ≤ B.card) hout (by omega) (by omega)
      hv hcap hdense
    omega
})

scoped macro "prove_edge_count_touch_cap_zero" : tactic =>
  set_option hygiene false in `(tactic| {
  by_contra! hlarge
  have hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card := by omega
  have hmax := maxDegree_le_of_activeTripleTouchCap G hd (r := 0) (by decide)
    hn hnotComplete (by simpa only [add_zero] using hcap) hdense
  have hdegree (v : V) : G.degree v ≤ d :=
    (G.degree_le_maxDegree v).trans (by simpa only [add_zero] using hmax)
  have hsum := degree_sum_le_of_degree_le (low := d) G hdegree
  rw [Nat.sub_self, zero_mul, add_zero, Nat.mul_comm (Fintype.card V)] at hsum
  omega
})

scoped macro "prove_edge_count_touch_cap_one" : tactic =>
  set_option hygiene false in `(tactic| {
  by_contra! hlarge
  have hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card := by omega
  have hmax := maxDegree_le_of_activeTripleTouchCap G hd (r := 1) (by decide)
    hn hnotComplete hcap hdense
  have hdegree (v : V) : G.degree v ≤ d + 1 := (G.degree_le_maxDegree v).trans hmax
  let S : Finset V := {v | d < G.degree v}
  have hS : S.card ≤ d + 2 := by
    by_contra! hS
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
    have hsub : S ⊆ closedNeighbors G a := by
      intro b hb
      by_cases hab : a = b
      · simp [closedNeighbors, hab]
      suffices G.Adj a b by simp [closedNeighbors, G.mem_neighborFinset, this]
      by_contra hnab
      have hpair := degree_add_degree_le_of_dense_touchCap G (by omega) hn hdense
        (fun v => (hdegree v).trans (by omega)) hcap hab
      rw [ite_eq_right hnab, add_zero] at hpair
      have hda : d < G.degree a := (mem_filter.mp ha).2
      have hdb : d < G.degree b := (mem_filter.mp hb).2
      omega
    have hcard := card_le_card hsub
    rw [card_closedNeighbors] at hcard
    have := hdegree a
    omega
  have hsum := degree_sum_le_of_degree_le (low := d) G hdegree
  change 2 * G.edgeFinset.card ≤ Fintype.card V * d + (d + 1 - d) * S.card at hsum
  rw [Nat.add_sub_cancel_left, one_mul, Nat.mul_comm (Fintype.card V)] at hsum
  omega
})

scoped macro "prove_edge_count_touch_cap_two" : tactic =>
  set_option hygiene false in `(tactic| {
  by_contra! hlarge
  have hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card := by omega
  have hmax := maxDegree_le_of_activeTripleTouchCap G hd (r := 2) (by decide)
    hn hnotComplete hcap hdense
  have hdegree (v : V) : G.degree v ≤ d + 2 := (G.degree_le_maxDegree v).trans hmax
  have hpair {a b : V} (hab : a ≠ b) :
      G.degree a + G.degree b + d ≤ 3 * d + 2 + (if G.Adj a b then 1 else 0) :=
    degree_add_degree_le_of_dense_touchCap G (by omega) hn hdense hdegree hcap hab
  by_cases htop : ∃ a, G.degree a = d + 2
  · obtain ⟨a, ha⟩ := htop
    have hpoint (v : V) : G.degree v ≤ d +
        (if v ∈ closedNeighbors G a then 1 else 0) + (if v = a then 1 else 0) := by
      by_cases hva : v = a
      · subst v
        simp [closedNeighbors, ha]
      rw [ite_eq_right hva, add_zero]
      have hv := hpair (Ne.symm hva)
      rw [ha] at hv
      by_cases hav : G.Adj a v
      · have hm : v ∈ closedNeighbors G a := by
          simp [closedNeighbors, G.mem_neighborFinset, hav]
        rw [ite_eq_left hm]
        rw [ite_eq_left hav] at hv
        omega
      · have hm : v ∉ closedNeighbors G a := by
          simp [closedNeighbors, G.mem_neighborFinset, hva, hav]
        rw [ite_eq_right hm]
        rw [ite_eq_right hav] at hv
        omega
    have hs := sum_le_sum (s := univ) (fun v _ => hpoint v)
    rw [G.sum_degrees_eq_twice_card_edges, sum_add_distrib, sum_add_distrib] at hs
    have hone : (∑ v : V, if v = a then (1 : ℕ) else 0) = 1 := by simp
    rw [hone] at hs
    simp only [sum_const, smul_eq_mul, card_univ, sum_boole, filter_mem_eq_inter, univ_inter,
      card_closedNeighbors, ha, Nat.mul_comm (Fintype.card V)] at hs
    change 2 * G.edgeFinset.card ≤ d * Fintype.card V + (d + 2 + 1) + 1 at hs
    omega
  · have hdegree' (v : V) : G.degree v ≤ d + 1 := by
      have hv := hdegree v
      have hne : G.degree v ≠ d + 2 := fun heq => htop ⟨v, heq⟩
      omega
    let S : Finset V := {v | d < G.degree v}
    have hS : S.card ≤ 2 * (d + 2) := by
      by_contra! hS
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
      obtain ⟨b, hb, hout⟩ := exists_mem_notMem_of_card_lt_card
        (show (closedNeighbors G a).card < S.card by
          rw [card_closedNeighbors]
          have := hdegree' a
          omega)
      obtain ⟨hab, hnab⟩ := outside_closedNeighbors G hout
      obtain ⟨w, hw, haw, hbw, hnaw, hnbw⟩ :=
        exists_outside_neighborhoods G S a b (by
          have := hdegree' a
          have := hdegree' b
          omega)
      have hi := internal_triple_card G hab haw hbw
      simp only [ite_eq_right hnab, ite_eq_right hnaw, ite_eq_right hnbw, add_zero] at hi
      have ht := hcap {a, b, w} (by simp [hab, haw, hbw]) (by rw [hi]; decide)
      have hsum := touching_add_internal G hab haw hbw
      rw [hi, add_zero] at hsum
      have hda : d < G.degree a := (mem_filter.mp ha).2
      have hdb : d < G.degree b := (mem_filter.mp hb).2
      have hdw : d < G.degree w := (mem_filter.mp hw).2
      omega
    have hsum := degree_sum_le_of_degree_le (low := d) G hdegree'
    change 2 * G.edgeFinset.card ≤ Fintype.card V * d + (d + 1 - d) * S.card at hsum
    rw [Nat.add_sub_cancel_left, one_mul, Nat.mul_comm (Fintype.card V)] at hsum
    omega
})

scoped macro "prove_outer_card_le" : tactic =>
  set_option hygiene false in `(tactic| {
  classical
  let m (i : ℕ) := k + 1 + 3 * d + i
  let b (i : ℕ) := (d * n + i * (d + 2)) / 2
  change X.card ≤ n.choose 2 - (if m 1 ≤ b 1 then m 1 else if m 2 ≤ b 2 then m 2 else m 3)
  have hpost : b 0 < m 0 := by
    dsimp [b, m]
    omega
  have hroom : m 3 ≤ (d + 1) * n / 2 := by
    dsimp [m]
    omega
  have hcommon := halfDegree_lt_commonNeighborCount hn
  have hpairs : m 3 < n.choose 2 :=
    (hroom.trans_lt hcommon).trans_le (Nat.choose_mono 2 (Nat.sub_le n 3))
  have hbudget : k + 1 + (commonNeighborCount n - (k + 1)) = commonNeighborCount n :=
    Nat.add_sub_of_le (by dsimp [m] at hroom; omega)
  have htriple := (outer_shortest_bridge X hbudget).mp hX
  have horder : 6 * d + 24 < Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using hn
  have hcut (i : ℕ) (hi : i ≤ 2) (hB : b i < m i)
      (capacity : ∀ Y : Finset (Edge n), omittedGraph Y ≠ ⊤ →
        ActiveTripleTouchCap (omittedGraph Y) (3 * d + i) → Y.card ≤ b i) :
      X.card ≤ n.choose 2 - m (i + 1) := by
    have hcount_lt : m i < n.choose 2 := by dsimp [m] at hpairs ⊢; omega
    by_contra! hlarge
    have hthin : n.choose 2 - m i ≤ X.card := by dsimp [m] at hlarge ⊢; omega
    obtain ⟨Y, hY, hfeasible⟩ :=
      thin_to_omissions_of_budget hbudget hcount_lt.le X htriple hthin
    have hnotComplete : omittedGraph Y ≠ ⊤ := by
      intro heq
      have hsame : (omittedGraph Y).edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
        ext z
        simp only [SimpleGraph.mem_edgeFinset, heq]
      have hcount := omitted_card Y
      rw [hsame, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, hY] at hcount
      exact hcount_lt.ne hcount.symm
    have hcap : ActiveTripleTouchCap (omittedGraph Y) (3 * d + i) := by
      intro T hT hactive
      have htouch := (omissionFeasible_iff_touching Y).mp hfeasible T hT (by omega)
      dsimp [m] at hY
      omega
    exact hB.not_ge (hY ▸ capacity Y hnotComplete hcap)
  by_cases hfirst : m 1 ≤ b 1
  · rw [ite_eq_left hfirst]
    exact hcut 0 (by decide) hpost (fun Y hnc hcap => by
      simpa only [b, zero_mul, add_zero, omitted_card, Fintype.card_fin] using
        edgeCount_le_of_activeTripleTouchCap_zero (omittedGraph Y) hd horder hnc
          (by simpa only [add_zero] using hcap))
  rw [ite_eq_right hfirst]
  by_cases hsecond : m 2 ≤ b 2
  · rw [ite_eq_left hsecond]
    exact hcut 1 (by decide) (lt_of_not_ge hfirst) (fun Y hnc hcap => by
      simpa only [b, one_mul, omitted_card, Fintype.card_fin] using
        edgeCount_le_of_activeTripleTouchCap_one (omittedGraph Y) hd horder hnc hcap)
  · rw [ite_eq_right hsecond]
    exact hcut 2 (by decide) (lt_of_not_ge hsecond) (fun Y hnc hcap => by
      simpa only [b, omitted_card, Fintype.card_fin] using
        edgeCount_le_of_activeTripleTouchCap_two (omittedGraph Y) hd horder hnc hcap)
})

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.VariableDegree.UpperBound
