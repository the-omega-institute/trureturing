/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityVariableDegree/UpperBound
   generality: G
   mirror-B: none(waiver:shared-proof-for-variable-degree-and-post-subcubic-outer-Kneser-visibility)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Active-triple capacity bounds for outer Kneser visibility at base degree at least three. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityInterval

/-! Omega original.

The density and active-triple caps in the omission graph give the three
cardinality bounds used on the outer visibility fault intervals.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.VariableDegree.UpperBound

open Finset DegreeTriple
open scoped BigOperators

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An active triple spans at most two edges. The cap counts edges touching it. -/
private def ActiveTripleTouchCap_aux (c : ℕ) : Prop :=
  ∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 2 → (touching G T).card ≤ c

private theorem internal_card_le_two_of_nonedge_aux {v x y : V}
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) (h : ¬G.Adj v y) :
    (internal G {v, x, y}).card ≤ 2 := by
  rw [internal_triple_card G hvx hvy hxy, ite_eq_right h]
  split_ifs <;> decide

private theorem touching_le_of_nonedge_aux {c : ℕ} (hcap : ActiveTripleTouchCap_aux G c)
    {v x y : V} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) (h : ¬G.Adj v y) :
    (touching G {v, x, y}).card ≤ c :=
  hcap _ (by simp [hvx, hvy, hxy]) (internal_card_le_two_of_nonedge_aux G hvx hvy hxy h)

/-- In a noncomplete graph of order at least three, each vertex lies in an active triple. -/
private theorem maxDegree_le_touchCap_aux {c : ℕ} (hn : 3 ≤ Fintype.card V)
    (hnotComplete : G ≠ ⊤) (hcap : ActiveTripleTouchCap_aux G c) : G.maxDegree ≤ c := by
  obtain ⟨a, b, hab, hnab⟩ : ∃ a b, a ≠ b ∧ ¬G.Adj a b := by
    by_contra! h
    apply hnotComplete
    ext a b
    rw [SimpleGraph.top_adj]
    exact ⟨SimpleGraph.Adj.ne, h a b⟩
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a, b} : Finset V).card < (univ : Finset V).card by
      simpa [hab] using (show 2 < Fintype.card V by omega))
  have haw : a ≠ w := fun h => hw (by simp [← h])
  have hwb : w ≠ b := fun h => hw (by simp [h])
  have hdegree {v x : V} (hax : a ≠ x) (hxb : x ≠ b) (hv : v ∈ ({a, x, b} : Finset V)) :
      G.degree v ≤ c :=
    (degree_le_touching G hv).trans (touching_le_of_nonedge_aux G hcap hax hab hxb hnab)
  apply G.maxDegree_le_of_forall_degree_le
  intro v
  by_cases hav : a = v
  · subst v
    exact hdegree haw hwb (by simp)
  by_cases hvb : v = b
  · subst v
    exact hdegree haw hwb (by simp)
  exact hdegree hav hvb (by simp)

/-- A pair outside the closed neighborhood has only its own possible internal edge
in the triple through the center. -/
private theorem degree_add_degree_le_of_outside_closedNeighbors_aux {c : ℕ}
    (hcap : ActiveTripleTouchCap_aux G c) {v x y : V}
    (hx : x ∉ closedNeighbors G v) (hy : y ∉ closedNeighbors G v) (hxy : x ≠ y) :
    G.degree v + (G.degree x + G.degree y) ≤ c + (if G.Adj x y then 1 else 0) := by
  obtain ⟨hvx, hnvx⟩ := outside_closedNeighbors G hx
  obtain ⟨hvy, hnvy⟩ := outside_closedNeighbors G hy
  have h := touching_add_internal G hvx hvy hxy
  rw [internal_triple_card G hvx hvy hxy, ite_eq_right hnvx, ite_eq_right hnvy,
    zero_add, zero_add] at h
  have ht := touching_le_of_nonedge_aux G hcap hvx hvy hxy hnvy
  omega

omit [DecidableEq V] in
/-- A pair bound with an allowance of one for adjacency controls the degree sum
on a set of at least three vertices. -/
private theorem twice_sum_degree_le_of_pair_cap_aux (B : Finset V) {k : ℕ} (ht : 3 ≤ B.card)
    (hpair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      G.degree x + G.degree y ≤ k + (if G.Adj x y then 1 else 0)) :
    2 * (∑ x ∈ B, G.degree x) ≤ (B.card + 1) * k := by
  classical
  obtain ⟨x, hx, hmax⟩ := B.exists_max_image (fun v => G.degree v) (card_pos.mp (by omega))
  by_cases hsmall : 2 * G.degree x ≤ k
  · calc
      2 * (∑ y ∈ B, G.degree y) = ∑ y ∈ B, 2 * G.degree y := by rw [mul_sum]
      _ ≤ ∑ _y ∈ B, k := sum_le_sum fun y hy =>
        (Nat.mul_le_mul_left 2 (hmax y hy)).trans hsmall
      _ = B.card * k := sum_const_nat (by simp)
      _ ≤ (B.card + 1) * k := Nat.mul_le_mul_right k (by omega)
  let U := B.erase x
  have hsum := sum_erase_add B (fun v => G.degree v) hx
  change (∑ y ∈ U, G.degree y) + G.degree x = _ at hsum
  have hcard : U.card + 1 = B.card := by
    dsimp [U]
    rw [card_erase_of_mem hx]
    omega
  have hrow : U.card * G.degree x + (∑ y ∈ U, G.degree y) ≤
      U.card * k + (U.filter (G.Adj x)).card := by
    have h := sum_le_sum (s := U) (fun y hy =>
      hpair x hx y (mem_of_mem_erase hy) (Ne.symm (mem_erase.mp hy).1))
    simpa only [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, Nat.cast_id] using h
  have hneighbor : (U.filter (G.Adj x)).card ≤ G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_le_card fun y hy => (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
  have hrow' := hrow.trans (Nat.add_le_add_left hneighbor _)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2 ≤ U.card by omega)
  rw [hu] at hrow'
  rw [← hcard, hu]
  have hmul := Nat.mul_le_mul_left u (show k ≤ 2 * G.degree x by omega)
  nlinarith only [hrow', hsum, hmul]

omit [DecidableEq V] in
private theorem sum_degree_le_of_pair_cap_at_one_aux (B : Finset V) {d : ℕ}
    (ht : 2 ≤ B.card) (hd : 1 ≤ d)
    (hpair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      G.degree x + G.degree y ≤ 2 * d - 1 + (if G.Adj x y then 1 else 0)) :
    (∑ x ∈ B, G.degree x) ≤ B.card * (d - 1) + (d + 1) := by
  classical
  have hpair' (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) (hxy : x ≠ y) :
      G.degree x + G.degree y ≤ 2 * d := by
    have h := hpair x hx y hy hxy
    split_ifs at h <;> omega
  by_cases hex : ∃ x ∈ B, d < G.degree x
  · obtain ⟨x, hx, hdx⟩ := hex
    obtain ⟨y, hy, hyx⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset V).card < B.card by simpa using (show 1 < B.card by omega))
    have hdx' : G.degree x ≤ 2 * d := by
      have h := hpair' x hx y hy (by simpa [eq_comm] using hyx)
      omega
    have hsum := sum_erase_add B (fun v => G.degree v) hx
    have hcard : (B.erase x).card + 1 = B.card := by rw [card_erase_of_mem hx]; omega
    have hlow : (∑ z ∈ B.erase x, G.degree z) ≤ (B.erase x).card * (d - 1) := by
      rw [← sum_const_nat (s := B.erase x) (f := fun _ => d - 1) (by simp)]
      apply sum_le_sum
      intro z hz
      have h := hpair' x hx z (mem_of_mem_erase hz) (Ne.symm (mem_erase.mp hz).1)
      omega
    rw [← hsum, ← hcard, Nat.add_mul]
    omega
  · push Not at hex
    let H := B.filter (fun x => d ≤ G.degree x)
    have hH : H.card ≤ d + 1 := by
      by_cases hne : H.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hsub : H ⊆ closedNeighbors G x := by
          intro y hy
          by_cases hxy : x = y
          · simp [closedNeighbors, hxy]
          have ⟨hxB, hdx⟩ := mem_filter.mp hx
          have ⟨hyB, hdy⟩ := mem_filter.mp hy
          have h := hpair x hxB y hyB hxy
          by_cases hadj : G.Adj x y
          · simp [closedNeighbors, hadj]
          · rw [ite_eq_right hadj] at h
            omega
        have h := card_le_card hsub
        rw [card_closedNeighbors] at h
        exact h.trans (Nat.add_le_add_right (hex x (mem_filter.mp hx).1) 1)
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
        omega
    calc
      (∑ x ∈ B, G.degree x) ≤
          ∑ x ∈ B, ((d - 1) + if d ≤ G.degree x then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have h := hex x hx
        split_ifs <;> omega
      _ = B.card * (d - 1) + H.card := by
        simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, Nat.cast_id, H]
      _ ≤ B.card * (d - 1) + (d + 1) := Nat.add_le_add_left hH _

private theorem order_le_of_middle_excess_aux {n b d a r k S : ℕ}
    (ha : 2 ≤ a) (ha' : a ≤ d + 2) (hr : r ≤ 2) (hk : k + a = 2 * d)
    (hb : b ≤ d + a + 3)
    (htotal : d * n ≤ b * (d + a + r) + S)
    (hs : 2 * S ≤ (n - b + 1) * k) (hbn : b ≤ n) :
    n ≤ 6 * d + 24 := by
  have hsplit : b + (n - b) = n := by omega
  have hs' : 2 * S + (n - b + 1) * a ≤ (n - b + 1) * (2 * d) := calc
    _ ≤ (n - b + 1) * k + (n - b + 1) * a := Nat.add_le_add_right hs _
    _ = _ := by rw [← Nat.mul_add, hk]
  have hbudget : n * a + a ≤ b * (a + 2 * (a + r)) + 2 * d := by
    rw [← hsplit] at htotal ⊢
    nlinarith only [htotal, hs']
  have hbudget' := hbudget.trans (Nat.add_le_add_right
    (Nat.mul_le_mul hb (show a + 2 * (a + r) ≤ 3 * a + 4 by omega)) (2 * d))
  have hpoly : (d + a + 3) * (3 * a + 4) + 2 * d ≤ (6 * d + 24) * a + a := by
    zify at ha ha' ⊢
    have h := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (a : ℤ) - 2 by omega) (show (a : ℤ) - (d : ℤ) - 2 ≤ 0 by omega)
    nlinarith only [h]
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right (hbudget'.trans hpoly))
    (by omega)

private theorem order_le_of_large_excess_aux {d r a : ℕ} {v : V} {B : Finset V}
    (hB : 2 ≤ B.card) (hout : ∀ y ∈ B, y ∉ closedNeighbors G v)
    (hd : 1 ≤ d) (ha : d + 2 < a) (hv : G.degree v = d + a + r)
    (hcap : ActiveTripleTouchCap_aux G (3 * d + r))
    (hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card) :
    Fintype.card V ≤ a + r + 1 := by
  have hlow (z : V) (hvz : v ≠ z) : G.degree z ≤ d - 1 := by
    obtain ⟨y, hy, hzy⟩ := exists_mem_notMem_of_card_lt_card
      (show ({z} : Finset V).card < B.card by simpa using (show 1 < B.card by omega))
    obtain ⟨hvy, hnvy⟩ := outside_closedNeighbors G (hout y hy)
    have hzy' : z ≠ y := by simpa [eq_comm] using hzy
    have hi := internal_card_le_two_of_nonedge_aux G hvz hvy hzy' hnvy
    have hsum := touching_add_internal G hvz hvy hzy'
    have ht := touching_le_of_nonedge_aux G hcap hvz hvy hzy' hnvy
    omega
  let U := (univ : Finset V).erase v
  have hcard : U.card + 1 = Fintype.card V := by
    dsimp [U]
    rw [card_erase_of_mem (mem_univ v), card_univ]
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have hsum := sum_erase_add univ (fun z => G.degree z) (mem_univ v)
  change (∑ z ∈ U, G.degree z) + G.degree v = _ at hsum
  rw [G.sum_degrees_eq_twice_card_edges, hv] at hsum
  have husum : (∑ z ∈ U, G.degree z) ≤ U.card * (d - 1) := calc
    _ ≤ ∑ _z ∈ U, (d - 1) := by
      apply sum_le_sum
      intro z hz
      exact hlow z (Ne.symm (mem_erase.mp hz).1)
    _ = U.card * (d - 1) := by simp
  have hu := Nat.add_le_add_right husum U.card
  rw [← Nat.mul_succ, show (d - 1).succ = d by omega] at hu
  rw [← hsum, ← hcard] at hdense
  have : U.card ≤ a + r := by nlinarith only [hu, hdense]
  omega

/-- At average degree at least `d`, the active-triple cap `3*d+r` forces
maximum degree at most `d+r` for each `r ≤ 2` at order greater than `6*d+24`. -/
private theorem maxDegree_le_of_activeTripleTouchCap_aux {d r : ℕ} (hd : 3 ≤ d) (hr : r ≤ 2)
    (hn : 6 * d + 24 < Fintype.card V) (hnotComplete : G ≠ ⊤)
    (hcap : ActiveTripleTouchCap_aux G (3 * d + r))
    (hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card) : G.maxDegree ≤ d + r := by
  by_contra! hlarge
  have hcrude := maxDegree_le_touchCap_aux G (by omega) hnotComplete hcap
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
    have h := degree_add_degree_le_of_outside_closedNeighbors_aux G hcap (hout x hx) (hout y hy) hxy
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
      sum_degree_le_of_pair_cap_at_one_aux G B (by omega) (by omega) hpair
    have hs' := Nat.add_le_add_right hs B.card
    rw [add_right_comm, ← Nat.mul_succ, show (d - 1).succ = d by omega] at hs'
    rw [← hsplit] at hdense'
    have horder : B.card + A.card ≤ A.card * (r + 2) + (d + 1) := by
      nlinarith only [hdense', hs']
    have hle := Nat.mul_le_mul (show A.card ≤ d + 4 by omega) (show r + 2 ≤ 4 by omega)
    omega
  by_cases hmiddle : a ≤ d + 2
  · have hs := twice_sum_degree_le_of_pair_cap_aux G B ht hpair
    have hcard : B.card = Fintype.card V - A.card := by omega
    rw [hcard] at hs
    have := order_le_of_middle_excess_aux (a := a) (k := 2 * d - a)
      (by omega) hmiddle hr (by omega) (by omega) hdense' hs (by omega)
    omega
  · have := order_le_of_large_excess_aux G (by omega : 2 ≤ B.card) hout (by omega) (by omega)
      hv hcap hdense
    omega

omit [DecidableEq V] in
/-- The density and the degree cap supply enough degree-at-least-`d` vertices
to find one outside any two closed neighborhoods. -/
private theorem exists_common_nonneighbor_of_degree_ge_aux {d : ℕ} (hd : 1 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V)
    (hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card)
    (hdegree : ∀ v, G.degree v ≤ d + 2) (a b : V) :
    ∃ w, d ≤ G.degree w ∧ a ≠ w ∧ b ≠ w ∧ ¬G.Adj a w ∧ ¬G.Adj b w := by
  let S : Finset V := {v | d - 1 < G.degree v}
  have hs := degree_sum_le_of_degree_le (low := d - 1) G hdegree
  change 2 * G.edgeFinset.card ≤ Fintype.card V * (d - 1) +
    (d + 2 - (d - 1)) * S.card at hs
  have hn_split : Fintype.card V * d =
      Fintype.card V * (d - 1) + Fintype.card V := by
    conv_lhs => rw [show d = (d - 1).succ by omega, Nat.mul_succ]
  rw [Nat.mul_comm d, hn_split] at hdense
  rw [show d + 2 - (d - 1) = 3 by omega] at hs
  obtain ⟨w, hw, haw, hbw, hnaw, hnbw⟩ :=
    exists_outside_neighborhoods G S a b (by
      have ha := hdegree a
      have hb := hdegree b
      omega)
  have hdw : d - 1 < G.degree w := (mem_filter.mp hw).2
  exact ⟨w, by omega, haw, hbw, hnaw, hnbw⟩

/-- Extend a pair by a common nonneighbor of degree at least `d`. -/
private theorem degree_add_degree_le_of_dense_touchCap_aux {c d : ℕ} (hd : 1 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V)
    (hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card)
    (hdegree : ∀ v, G.degree v ≤ d + 2) (hcap : ActiveTripleTouchCap_aux G c)
    {a b : V} (hab : a ≠ b) :
    G.degree a + G.degree b + d ≤ c + (if G.Adj a b then 1 else 0) := by
  obtain ⟨w, hw, haw, hbw, hnaw, hnbw⟩ :=
    exists_common_nonneighbor_of_degree_ge_aux G hd hn hdense hdegree a b
  have htouch := hcap {a, b, w} (by simp [hab, haw, hbw])
    ((internal_triple_le_one G hnaw hnbw).trans (by decide))
  have hsum := touching_triple G hab haw hbw hnaw hnbw
  omega

/-- The edge capacity upper bound at active-triple touch cap `3*d`. -/
private theorem edgeCount_le_of_activeTripleTouchCap_zero_aux {d : ℕ} (hd : 3 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V) (hnotComplete : G ≠ ⊤)
    (hcap : ActiveTripleTouchCap_aux G (3 * d)) :
    G.edgeFinset.card ≤ d * Fintype.card V / 2 := by
  by_contra! hlarge
  have hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card := by omega
  have hmax := maxDegree_le_of_activeTripleTouchCap_aux G hd (r := 0) (by decide)
    hn hnotComplete (by simpa only [add_zero] using hcap) hdense
  have hdegree (v : V) : G.degree v ≤ d :=
    (G.degree_le_maxDegree v).trans (by simpa only [add_zero] using hmax)
  have hsum := degree_sum_le_of_degree_le (low := d) G hdegree
  rw [Nat.sub_self, zero_mul, add_zero, Nat.mul_comm (Fintype.card V)] at hsum
  omega

/-- The edge capacity upper bound at active-triple touch cap `3*d+1`. -/
private theorem edgeCount_le_of_activeTripleTouchCap_one_aux {d : ℕ} (hd : 3 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V) (hnotComplete : G ≠ ⊤)
    (hcap : ActiveTripleTouchCap_aux G (3 * d + 1)) :
    G.edgeFinset.card ≤ (d * Fintype.card V + (d + 2)) / 2 := by
  by_contra! hlarge
  have hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card := by omega
  have hmax := maxDegree_le_of_activeTripleTouchCap_aux G hd (r := 1) (by decide)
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
      have hpair := degree_add_degree_le_of_dense_touchCap_aux G (by omega) hn hdense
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

/-- The edge capacity upper bound at active-triple touch cap `3*d+2`. -/
private theorem edgeCount_le_of_activeTripleTouchCap_two_aux {d : ℕ} (hd : 3 ≤ d)
    (hn : 6 * d + 24 < Fintype.card V) (hnotComplete : G ≠ ⊤)
    (hcap : ActiveTripleTouchCap_aux G (3 * d + 2)) :
    G.edgeFinset.card ≤ (d * Fintype.card V + 2 * (d + 2)) / 2 := by
  by_contra! hlarge
  have hdense : d * Fintype.card V ≤ 2 * G.edgeFinset.card := by omega
  have hmax := maxDegree_le_of_activeTripleTouchCap_aux G hd (r := 2) (by decide)
    hn hnotComplete hcap hdense
  have hdegree (v : V) : G.degree v ≤ d + 2 := (G.degree_le_maxDegree v).trans hmax
  have hpair {a b : V} (hab : a ≠ b) :
      G.degree a + G.degree b + d ≤ 3 * d + 2 + (if G.Adj a b then 1 else 0) :=
    degree_add_degree_le_of_dense_touchCap_aux G (by omega) hn hdense hdegree hcap hab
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

end Graph

private theorem halfDegree_lt_commonNeighborCount_aux {n d : ℕ} (hn : 6 * d + 24 < n) :
    (d + 1) * n / 2 < commonNeighborCount n := by
  let q := n - 8
  have hn_split : n = q + 8 := by dsimp [q]; omega
  have hmul := Nat.mul_le_mul_right n (show d + 1 ≤ q by dsimp [q]; omega)
  have hprod : (d + 1) * n + 2 ≤ (q + 5) * (q + 4) := by
    rw [hn_split] at hmul ⊢
    nlinarith only [hmul]
  rw [commonNeighborCount, Nat.choose_two_right, show n - 3 = q + 5 by omega,
    show q + 5 - 1 = q + 4 by omega]
  omega

/-- The outer shortest-path upper bound on the fault interval for degree `d`.
The first branch whose omission count fits its capacity determines the bound. -/
private theorem outerShortest_card_le_variableDegree_aux {n d k : ℕ} (hd : 3 ≤ d)
    (hn : 6 * d + 24 < n)
    (hlo : d * n / 2 - 3 * d ≤ k)
    (hhi : k < (d + 1) * n / 2 - 3 * (d + 1))
    {X : Finset (Edge n)} (hX : OuterShortest X k) :
    let m (i : ℕ) := k + 1 + 3 * d + i
    let b (i : ℕ) := (d * n + i * (d + 2)) / 2
    X.card ≤ n.choose 2 -
      (if m 1 ≤ b 1 then m 1 else if m 2 ≤ b 2 then m 2 else m 3) := by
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
  have hcommon := halfDegree_lt_commonNeighborCount_aux hn
  have hpairs : m 3 < n.choose 2 :=
    (hroom.trans_lt hcommon).trans_le (Nat.choose_mono 2 (Nat.sub_le n 3))
  have hbudget : k + 1 + (commonNeighborCount n - (k + 1)) = commonNeighborCount n :=
    Nat.add_sub_of_le (by dsimp [m] at hroom; omega)
  have htriple := (outer_shortest_bridge X hbudget).mp hX
  have horder : 6 * d + 24 < Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using hn
  have hcut (i : ℕ) (hi : i ≤ 2) (hB : b i < m i)
      (capacity : ∀ Y : Finset (Edge n), omittedGraph Y ≠ ⊤ →
        ActiveTripleTouchCap_aux (omittedGraph Y) (3 * d + i) → Y.card ≤ b i) :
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
    have hcap : ActiveTripleTouchCap_aux (omittedGraph Y) (3 * d + i) := by
      intro T hT hactive
      have htouch := (omissionFeasible_iff_touching Y).mp hfeasible T hT (by omega)
      dsimp [m] at hY
      omega
    exact hB.not_ge (hY ▸ capacity Y hnotComplete hcap)
  by_cases hfirst : m 1 ≤ b 1
  · rw [ite_eq_left hfirst]
    exact hcut 0 (by decide) hpost (fun Y hnc hcap => by
      simpa only [b, zero_mul, add_zero, omitted_card, Fintype.card_fin] using
        edgeCount_le_of_activeTripleTouchCap_zero_aux (omittedGraph Y) hd horder hnc
          (by simpa only [add_zero] using hcap))
  rw [ite_eq_right hfirst]
  by_cases hsecond : m 2 ≤ b 2
  · rw [ite_eq_left hsecond]
    exact hcut 1 (by decide) (lt_of_not_ge hfirst) (fun Y hnc hcap => by
      simpa only [b, one_mul, omitted_card, Fintype.card_fin] using
        edgeCount_le_of_activeTripleTouchCap_one_aux (omittedGraph Y) hd horder hnc hcap)
  · rw [ite_eq_right hsecond]
    exact hcut 2 (by decide) (lt_of_not_ge hsecond) (fun Y hnc hcap => by
      simpa only [b, omitted_card, Fintype.card_fin] using
        edgeCount_le_of_activeTripleTouchCap_two_aux (omittedGraph Y) hd horder hnc hcap)

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.VariableDegree.UpperBound
