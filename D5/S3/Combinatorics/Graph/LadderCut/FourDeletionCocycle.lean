/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The integral majority cocycle on the four-deletion ladder complex. -/

import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionCocyclePrism

/-! On the even seam, the integral majority cocycle represents the unit
obstruction to an alternating edge primitive. -/

set_option autoImplicit false

namespace BipartiteLadder.FourDeletionCocycle

variable {n : ℕ} [NeZero n] {twisted : Bool}

private def orderEdge (i j : Fin n) : ℤ :=
  (if i < j then 1 else 0) - (if j < i then 1 else 0)

private def columnOrientation (i j k : Fin n) : ℤ :=
  edgeCoboundary orderEdge i j k

omit [NeZero n] in
private theorem orderEdge_anti (i j : Fin n) : orderEdge i j = -orderEdge j i := by
  unfold orderEdge
  omega

omit [NeZero n] in
private theorem columnOrientation_swap (i j k : Fin n) :
    columnOrientation j i k = -columnOrientation i j k := by
  unfold columnOrientation edgeCoboundary
  rw [orderEdge_anti j i]
  omega

omit [NeZero n] in
private theorem columnOrientation_cycle (i j k : Fin n) :
    columnOrientation j k i = columnOrientation i j k := by
  unfold columnOrientation edgeCoboundary
  rw [orderEdge_anti k i, orderEdge_anti j i]
  omega

omit [NeZero n] in
private theorem columnOrientation_repeat (i j : Fin n) : columnOrientation i i j = 0 := by
  simp [columnOrientation, edgeCoboundary, orderEdge]

private theorem columnOrientation_forward (i j : Fin n) (hi : j ≠ i) (hj : j ≠ next i) :
    columnOrientation i (next i) j = 1 := by
  have h₁ := i.isLt
  have h₂ := j.isLt
  have h₃ := (next i).isLt
  have h₄ := Fin.val_ne_of_ne hi
  have h₅ := Fin.val_ne_of_ne hj
  unfold columnOrientation edgeCoboundary orderEdge
  simp only [Fin.lt_def]
  rcases next_index i with h | ⟨h, hw⟩ <;> split_ifs <;> omega

private def majorityWeight (a b c : Bool) : ℤ :=
  if (a && b) || (b && c) || (c && a) then 1 else 0

private theorem majorityWeight_swap (a b c : Bool) :
    majorityWeight b a c = majorityWeight a b c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem majorityWeight_cycle (a b c : Bool) :
    majorityWeight b c a = majorityWeight a b c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem majorityWeight_pair (a b : Bool) :
    majorityWeight a a b = if a then 1 else 0 := by
  cases a <;> cases b <;> rfl

/-- The integral triangle evaluation is the majority of the propagated
bipartition labels, multiplied by the sign of the cyclic column order. -/
def majorityEval (u v w : Vertex n) : ℤ :=
  majorityWeight (diagonalRow u.1 u.2) (diagonalRow v.1 v.2) (diagonalRow w.1 w.2) *
    columnOrientation u.1 v.1 w.1

omit [NeZero n] in
private theorem majorityEval_swap (u v w : Vertex n) :
    majorityEval v u w = -majorityEval u v w := by
  unfold majorityEval
  rw [majorityWeight_swap, columnOrientation_swap, mul_neg]

omit [NeZero n] in
private theorem majorityEval_cycle (u v w : Vertex n) :
    majorityEval v w u = majorityEval u v w := by
  unfold majorityEval
  rw [majorityWeight_cycle, columnOrientation_cycle]

omit [NeZero n] in
private theorem majorityEval_repeat (u v w : Vertex n) (h : u.1 = v.1) :
    majorityEval u v w = 0 := by
  unfold majorityEval
  rw [h, columnOrientation_repeat, mul_zero]

private theorem diagonalRow_forward (h : Allowed n twisted) (i : Fin n) (b : Bool) :
    diagonalRow (next i) (blockedRail twisted i b) = diagonalRow i b := by
  have hi := i.isLt
  have hs := (next i).isLt
  rcases next_index i with hstep | ⟨hw, he⟩
  · have hnwrap : i.val + 1 ≠ n := by omega
    by_cases hp : i.val % 2 = 0
    · have hq : (next i).val % 2 ≠ 0 := by omega
      simp [diagonalRow, blockedRail, nextRail, hp, hq, hnwrap]
    · have hq : (next i).val % 2 = 0 := by omega
      simp [diagonalRow, blockedRail, nextRail, hp, hq, hnwrap]
  · cases twisted
    · have hp : i.val % 2 ≠ 0 := by simp [Allowed] at h; omega
      simp [diagonalRow, blockedRail, nextRail, hw, he, hp]
    · have hp : i.val % 2 = 0 := by simp [Allowed] at h; omega
      simp [diagonalRow, blockedRail, nextRail, hw, he, hp]

private theorem majorityEval_forward (h : Allowed n twisted) (i : Fin n) (b : Bool)
    (w : Vertex n) (hi : w.1 ≠ i) (hj : w.1 ≠ next i) :
    majorityEval (i, b) (diagonalEnd twisted i b) w =
      if diagonalRow i b then 1 else 0 := by
  simp only [majorityEval, diagonalEnd, diagonalRow_forward h, majorityWeight_pair,
    columnOrientation_forward i w.1 hi hj, mul_one]

omit [NeZero n] in
private theorem majorityEval_swap_last (u v w : Vertex n) :
    majorityEval u w v = -majorityEval u v w := by
  rw [← majorityEval_cycle u w v, ← majorityEval_cycle u v w]
  exact majorityEval_swap v w u

omit [NeZero n] in
private theorem majorityEval_repeat_last (u v w : Vertex n) (h : v.1 = w.1) :
    majorityEval u v w = 0 :=
  (majorityEval_cycle u v w).symm.trans (majorityEval_repeat v w u h)

private def majorityBoundary (u v w x : Vertex n) : ℤ :=
  majorityEval v w x - majorityEval u w x + majorityEval u v x - majorityEval u v w

set_option maxHeartbeats 1200000 in
-- The case split checks every permutation of the four vertices.
omit [NeZero n] in
private theorem majorityBoundary_reorder {u v w x a b c d : Vertex n}
    (hcard : ({u, v, w, x} : Finset (Vertex n)).card = 4)
    (heq : ({u, v, w, x} : Finset (Vertex n)) = {a, b, c, d})
    (hz : majorityBoundary a b c d = 0) : majorityBoundary u v w x = 0 := by
  have s₁ (a b c d : Vertex n) (h : majorityBoundary a b c d = 0) :
      majorityBoundary b a c d = 0 := by
    unfold majorityBoundary at *
    rw [majorityEval_swap a b c, majorityEval_swap a b d]
    omega
  have s₂ (a b c d : Vertex n) (h : majorityBoundary a b c d = 0) :
      majorityBoundary a c b d = 0 := by
    unfold majorityBoundary at *
    rw [majorityEval_swap b c d, majorityEval_swap_last a b c]
    omega
  have s₃ (a b c d : Vertex n) (h : majorityBoundary a b c d = 0) :
      majorityBoundary a b d c = 0 := by
    unfold majorityBoundary at *
    rw [majorityEval_swap_last b c d, majorityEval_swap_last a c d]
    omega
  have mem (y : Vertex n) (hy : y ∈ ({u, v, w, x} : Finset (Vertex n))) :
      y = a ∨ y = b ∨ y = c ∨ y = d := by
    simpa only [heq, Finset.mem_insert, Finset.mem_singleton] using hy
  have hu := mem u (by simp)
  have hv := mem v (by simp)
  have hw := mem w (by simp)
  have hx := mem x (by simp)
  have hu' : u ∉ ({v, w, x} : Finset (Vertex n)) := by
    intro h
    rw [Finset.insert_eq_of_mem h] at hcard
    have hle : ({v, w, x} : Finset (Vertex n)).card ≤ 3 := Finset.card_le_three
    omega
  have hv' : v ∉ ({w, x} : Finset (Vertex n)) := by
    intro h
    rw [Finset.insert_eq_of_mem h] at hcard
    have hle : ({u, w, x} : Finset (Vertex n)).card ≤ 3 := Finset.card_le_three
    omega
  have hw' : w ≠ x := by
    intro he
    subst w
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self x)] at hcard
    have hle : ({u, v, x} : Finset (Vertex n)).card ≤ 3 := Finset.card_le_three
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu' hv'
  obtain ⟨huv, huw, hux⟩ := hu'
  obtain ⟨hvw, hvx⟩ := hv'
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl <;> try contradiction
  all_goals rcases hw with rfl | rfl | rfl | rfl <;> try contradiction
  all_goals rcases hx with rfl | rfl | rfl | rfl <;> try contradiction
  all_goals first
    | exact hz
    | exact s₁ _ _ _ _ hz
    | exact s₂ _ _ _ _ hz
    | exact s₃ _ _ _ _ hz
    | exact s₂ _ _ _ _ (s₁ _ _ _ _ hz)
    | exact s₃ _ _ _ _ (s₁ _ _ _ _ hz)
    | exact s₁ _ _ _ _ (s₂ _ _ _ _ hz)
    | exact s₃ _ _ _ _ (s₂ _ _ _ _ hz)
    | exact s₂ _ _ _ _ (s₃ _ _ _ _ hz)
    | exact s₁ _ _ _ _ (s₂ _ _ _ _ (s₁ _ _ _ _ hz))
    | exact s₃ _ _ _ _ (s₂ _ _ _ _ (s₁ _ _ _ _ hz))
    | exact s₂ _ _ _ _ (s₃ _ _ _ _ (s₁ _ _ _ _ hz))
    | exact s₃ _ _ _ _ (s₁ _ _ _ _ (s₂ _ _ _ _ hz))
    | exact s₂ _ _ _ _ (s₃ _ _ _ _ (s₂ _ _ _ _ hz))
    | exact s₁ _ _ _ _ (s₂ _ _ _ _ (s₃ _ _ _ _ hz))
    | exact s₃ _ _ _ _ (s₁ _ _ _ _ (s₂ _ _ _ _ (s₁ _ _ _ _ hz)))
    | exact s₂ _ _ _ _ (s₃ _ _ _ _ (s₂ _ _ _ _ (s₁ _ _ _ _ hz)))
    | exact s₁ _ _ _ _ (s₂ _ _ _ _ (s₃ _ _ _ _ (s₁ _ _ _ _ hz)))
    | exact s₂ _ _ _ _ (s₃ _ _ _ _ (s₁ _ _ _ _ (s₂ _ _ _ _ hz)))
    | exact s₁ _ _ _ _ (s₂ _ _ _ _ (s₃ _ _ _ _ (s₂ _ _ _ _ hz)))
    | exact s₂ _ _ _ _ (s₃ _ _ _ _ (s₁ _ _ _ _ (s₂ _ _ _ _ (s₁ _ _ _ _ hz))))
    | exact s₁ _ _ _ _ (s₂ _ _ _ _ (s₃ _ _ _ _ (s₂ _ _ _ _ (s₁ _ _ _ _ hz))))
    | exact s₁ _ _ _ _ (s₂ _ _ _ _ (s₃ _ _ _ _ (s₁ _ _ _ _ (s₂ _ _ _ _ hz))))
    | exact s₁ _ _ _ _ (s₂ _ _ _ _ (s₃ _ _ _ _ (s₁ _ _ _ _ (s₂ _ _ _ _ (s₁ _ _ _ _ hz)))))

omit [NeZero n] in
private theorem majorityBoundary_rungs (i j : Fin n) :
    majorityBoundary (i, false) (i, true) (j, false) (j, true) = 0 := by
  unfold majorityBoundary
  rw [majorityEval_repeat_last (i, true) (j, false) (j, true) rfl,
    majorityEval_repeat_last (i, false) (j, false) (j, true) rfl,
    majorityEval_repeat (i, false) (i, true) (j, true) rfl,
    majorityEval_repeat (i, false) (i, true) (j, false) rfl]
  omega

private theorem majorityBoundary_diagonal_rung (h : Allowed n twisted)
    (i j : Fin n) (b : Bool) (hi : j ≠ i) (hj : j ≠ next i) :
    majorityBoundary (i, b) (diagonalEnd twisted i b) (j, false) (j, true) = 0 := by
  unfold majorityBoundary
  rw [majorityEval_repeat_last (diagonalEnd twisted i b) (j, false) (j, true) rfl,
    majorityEval_repeat_last (i, b) (j, false) (j, true) rfl,
    majorityEval_forward h i b (j, true) hi hj,
    majorityEval_forward h i b (j, false) hi hj]
  omega

private theorem majorityBoundary_disjoint (h : Allowed n twisted) (i j : Fin n) (b r : Bool)
    (hij : i ≠ j) (hisj : next i ≠ j) (hjsi : next j ≠ i) :
    majorityBoundary (i, b) (diagonalEnd twisted i b) (j, r) (diagonalEnd twisted j r) = 0 := by
  have hs : next i ≠ next j := fun he => hij (add_right_cancel he)
  unfold majorityBoundary
  rw [← majorityEval_cycle (diagonalEnd twisted i b) (j, r) (diagonalEnd twisted j r),
    ← majorityEval_cycle (i, b) (j, r) (diagonalEnd twisted j r),
    majorityEval_forward h j r (diagonalEnd twisted i b) hisj hs,
    majorityEval_forward h j r (i, b) hij hjsi.symm,
    majorityEval_forward h i b (diagonalEnd twisted j r) hjsi hs.symm,
    majorityEval_forward h i b (j, r) hij.symm hisj.symm]
  omega

private theorem majorityBoundary_meeting (h : Allowed n twisted)
    (i : Fin n) (b : Bool) (x : Vertex n) :
    majorityBoundary (i, b) (diagonalEnd twisted i b)
      (diagonalEnd twisted (next i) (blockedRail twisted i b)) x = 0 := by
  unfold majorityBoundary majorityEval
  simp only [diagonalEnd, diagonalRow_forward h, majorityWeight_pair]
  unfold columnOrientation edgeCoboundary
  cases diagonalRow i b <;> simp
  omega

private theorem majorityBoundary_cut (h : Allowed n twisted) (hn : 5 ≤ n)
    (u v w x : Vertex n) (hd : ({u, v, w, x} : Finset (Vertex n)).card = 4)
    (hf : ({u, v, w, x} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn) :
    majorityBoundary u v w x = 0 := by
  let d : Finset (Vertex n) := {u, v, w, x}
  have pattern : fourDeletionPattern twisted d := by
    obtain ⟨_, s, hs, hdis, hsub⟩ := hf
    have heq : d = s := Finset.eq_of_subset_of_card_le hsub (by rw [hs, hd])
    rw [heq]
    exact (row_not_connected_iff_fourDeletionPattern twisted hn hs).mp hdis
  have finish {a b c e : Vertex n}
      (ha : a ∈ d) (hb : b ∈ d) (hc : c ∈ d) (he : e ∈ d)
      (hcard : ({a, b, c, e} : Finset (Vertex n)).card = 4)
      (hz : majorityBoundary a b c e = 0) : majorityBoundary u v w x = 0 := by
    apply majorityBoundary_reorder hd _ hz
    have hsub : ({a, b, c, e} : Finset (Vertex n)) ⊆ d := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨ha, hb, hc, he⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hd, hcard])).symm
  have rung (i : Fin n) (hi : i ∈ emptyColumns d) : (i, false) ∈ d ∧ (i, true) ∈ d :=
    empty_iff.mp hi
  have unique (he : emptyColumns d = ∅) (i : Fin n) (b r : Bool)
      (hb : (i, b) ∈ d) (hr : (i, r) ∈ d) : b = r := by
    by_contra hne
    have he' : i ∈ emptyColumns d := empty_iff.mpr (by cases b <;> cases r <;> simp_all)
    simp [he] at he'
  have meeting (he : emptyColumns d = ∅) (i : Fin n)
      (hi : nonmatchingSurvivors twisted d i)
      (hj : nonmatchingSurvivors twisted d (next i)) : majorityBoundary u v w x = 0 := by
    obtain ⟨b, hb, hnextb⟩ := blocked_deleted_pair hi
    obtain ⟨r, hr, hnextr⟩ := blocked_deleted_pair hj
    have hrow := unique he (next i) r _ hr hnextb
    subst r
    let a : Vertex n := (i, b)
    let p := diagonalEnd twisted i b
    let q := diagonalEnd twisted (next i) (blockedRail twisted i b)
    have hsub : ({a, p, q} : Finset (Vertex n)) ⊆ d := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hb, hnextb, hnextr⟩
    obtain ⟨⟨h₁, h₂, _, _⟩, ⟨h₃, _, _⟩, _, _⟩ := next_steps_distinct i hn
    have hcard : ({a, p, q} : Finset (Vertex n)).card = 3 := Finset.card_eq_three.mpr
      ⟨_, _, _, fun e => h₁ (congrArg Prod.fst e), fun e => h₂ (congrArg Prod.fst e),
        fun e => h₃ (congrArg Prod.fst e), rfl⟩
    obtain ⟨e, hne, hde⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsub, by rw [hcard, hd]⟩
    have hset : ({a, p, q, e} : Finset (Vertex n)) = d := by
      rw [← hde]
      ext t
      simp [or_left_comm, or_comm]
    exact finish hb hnextb hnextr (by rw [← hde]; simp) (hset.symm ▸ hd)
      (majorityBoundary_meeting h i b e)
  rcases pattern with ⟨i, j, hij, he, _, _, _⟩ | ⟨e, hempty, _, i, hi⟩ |
    ⟨he, _, i, j, hij, hi, hj⟩
  · obtain ⟨ha, hb⟩ := rung i (by simp [he])
    obtain ⟨hc, hd'⟩ := rung j (by simp [he])
    exact finish ha hb hc hd' (Finset.card_eq_four.mpr
      ⟨_, _, _, _, by simp, by simp [hij], by simp [hij], by simp [hij], by simp [hij],
        by simp, rfl⟩) (majorityBoundary_rungs i j)
  · obtain ⟨hb, hc⟩ := rung e (by simp [hempty])
    have hne (j : Fin n) (b : Bool) (hnot : (j, b) ∉ d) : e ≠ j := by
      rintro rfl
      cases b
      · exact hnot hb
      · exact hnot hc
    obtain ⟨b, hleft, hright⟩ := blocked_deleted_pair hi
    obtain ⟨r, s, hr, _, hs, _, _⟩ := hi
    have hl := hne i r hr
    have hrt := hne (next i) s hs
    exact finish hleft hright hb hc
      (rung_diagonal_face (twisted := twisted) (hn := hn) i e b hl hrt).1
      (majorityBoundary_diagonal_rung h i e b hl hrt)
  · by_cases hforward : next i = j
    · subst j
      exact meeting he i hi hj
    by_cases hback : next j = i
    · subst i
      exact meeting he j hj hi
    obtain ⟨b, hleft, hright⟩ := blocked_deleted_pair hi
    obtain ⟨r, hleft', hright'⟩ := blocked_deleted_pair hj
    exact finish hleft hright hleft' hright'
      (disjoint_diagonals_face (twisted := twisted) (hn := hn) i j b r hij hforward hback).1
      (majorityBoundary_disjoint h i j b r hij hforward hback)

/-- When the diagonal labels agree at the seam, the integral majority
evaluation is alternating and closed on every four-deletion tetrahedron. -/
def majorityCocycle (h : Allowed n twisted) (hn : 5 ≤ n) : Cocycle twisted hn ℤ where
  eval := majorityEval
  swap := majorityEval_swap
  cycle := majorityEval_cycle
  degenerate u v := majorityEval_repeat u u v rfl
  closed := majorityBoundary_cut h hn

/-- The majority cocycle already vanishes on every repeated-column triangle. -/
theorem majorityCocycle_normalized (h : Allowed n twisted) (hn : 5 ≤ n) :
    RepeatedColumnZero (majorityCocycle h hn) :=
  majorityEval_repeat

/-- The integral majority cocycle takes value one on the oriented prism. -/
theorem meetingCycleValue_majorityCocycle (h : Allowed n twisted) (hn : 5 ≤ n) :
    meetingCycleValue twisted (majorityCocycle h hn).eval = 1 := by
  rw [meetingCycleValue_eq_difference _ (majorityCocycle_normalized h hn)]
  obtain ⟨⟨_, h₁, _, _⟩, ⟨h₂, _, _⟩, _, _⟩ := next_steps_distinct (0 : Fin n) hn
  change majorityEval (0, true) (diagonalEnd twisted 0 true) (next (next 0), false) -
    majorityEval (0, false) (diagonalEnd twisted 0 false) (next (next 0), false) = 1
  rw [majorityEval_forward h 0 true _ h₁.symm h₂.symm,
    majorityEval_forward h 0 false _ h₁.symm h₂.symm]
  simp [diagonalRow]

end BipartiteLadder.FourDeletionCocycle
