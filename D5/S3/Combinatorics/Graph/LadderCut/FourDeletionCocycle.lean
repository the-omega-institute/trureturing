/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Oriented triangle cocycle elimination in the four-deletion ladder complex. -/

import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionFaces
import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionSeam
import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionPrimitive
import Mathlib.Tactic.Abel

/-! Two-column normalization holds for either seam. The common signed
diagonal difference is detected by an oriented prism cycle. When it vanishes,
a column primitive and neighborhood completion give a coboundary on every
triangle face. -/

set_option autoImplicit false

namespace BipartiteLadder.FourDeletionCocycle

variable {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]

/-- An alternating evaluation on ordered triples, closed on actual four-deletion
tetrahedra. Values on nonfaces carry no constraint beyond alternation. -/
structure Cocycle (twisted : Bool) (hn : 5 ≤ n) (A : Type*) [AddCommGroup A] where
  eval : Vertex n → Vertex n → Vertex n → A
  swap (u v w : Vertex n) : eval v u w = -eval u v w
  cycle (u v w : Vertex n) : eval v w u = eval u v w
  degenerate (u v : Vertex n) : eval u u v = 0
  closed (u v w x : Vertex n) (hcard : ({u, v, w, x} : Finset (Vertex n)).card = 4)
      (hface : ({u, v, w, x} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn) :
    eval v w x - eval u w x + eval u v x - eval u v w = 0

/-- A triangle evaluation normalized to vanish on triples that repeat a column.
Cyclic symmetry gives the vanishing for each of the three positions. -/
def RepeatedColumnZero {twisted : Bool} {hn : 5 ≤ n} (c : Cocycle twisted hn A) : Prop :=
  ∀ u v w, u.1 = v.1 → c.eval u v w = 0

variable {twisted : Bool} {hn : 5 ≤ n}

private theorem zero_last {c : Cocycle twisted hn A} (hc : RepeatedColumnZero c)
    {u v w : Vertex n} (h : v.1 = w.1) : c.eval u v w = 0 :=
  (c.cycle u v w).symm.trans (hc v w u h)

private theorem zero_outer {c : Cocycle twisted hn A} (hc : RepeatedColumnZero c)
    {u v w : Vertex n} (h : u.1 = w.1) : c.eval u v w = 0 :=
  (c.cycle u v w).symm.trans ((c.cycle v w u).symm.trans (hc w u v h.symm))

/-- The terminal vertex of a forward auxiliary diagonal. -/
def diagonalEnd (twisted : Bool) (i : Fin n) (b : Bool) : Vertex n :=
  (next i, blockedRail twisted i b)

omit [NeZero n] in
private theorem empty_iff {d : Finset (Vertex n)} {i : Fin n} :
    i ∈ emptyColumns d ↔ (i, false) ∈ d ∧ (i, true) ∈ d := by
  simp [emptyColumns]

private theorem nonmatching_of_deleted_diagonal {d : Finset (Vertex n)}
    (i : Fin n) (b : Bool)
    (hleft : ∀ a, (i, a) ∈ d ↔ a = b)
    (hright : ∀ a, (next i, a) ∈ d ↔ a = blockedRail twisted i b) :
    nonmatchingSurvivors twisted d i := by
  refine ⟨!b, !(blockedRail twisted i b), ?_, ?_, ?_, ?_, ?_⟩
  · simp [hleft]
  · simp [hleft]
  · simp [hright]
  · simp [hright]
  · by_cases h : i.val + 1 = n ∧ twisted = true <;>
      simp [blockedRail, nextRail, h]

private theorem rung_diagonal_face (i j : Fin n) (b : Bool)
    (hji : j ≠ i) (hjs : j ≠ next i) :
    let d : Finset (Vertex n) := {(i, b), diagonalEnd twisted i b, (j, false), (j, true)}
    d.card = 4 ∧ d ∈ fourDeletionCutComplex twisted hn := by
  let r := blockedRail twisted i b
  let d : Finset (Vertex n) := {(i, b), (next i, r), (j, false), (j, true)}
  have hs := next_ne (by omega : 2 ≤ n) i
  have hd : d.card = 4 := Finset.card_eq_four.mpr
    ⟨_, _, _, _, by simp [hs.symm], by simp [hji.symm], by simp [hji.symm],
      by simp [hjs.symm], by simp [hjs.symm], by simp, rfl⟩
  have hempty : emptyColumns d = {j} := by
    ext k
    rw [empty_iff, Finset.mem_singleton]
    by_cases hk : k = j
    · subst k
      simp [d]
    · simp only [d, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hk,
        false_and, or_false]
      by_cases hi : k = i
      · subst k
        cases b <;> simp [hs.symm]
      · by_cases hks : k = next i
        · cases r <;> simp [hks, hs]
        · simp [hi, hks]
  have hblocked : nonmatchingSurvivors twisted d i := by
    apply nonmatching_of_deleted_diagonal i b
    · intro a
      simp [d, Prod.mk.injEq, hs.symm, hji.symm]
    · intro a
      simp [d, Prod.mk.injEq, hs, hjs.symm, r]
  have hcount := card_eq_card_singleDeletionColumns_add_twice_card_emptyColumns d
  rw [hd, hempty, Finset.card_singleton] at hcount
  exact ⟨hd, ((fourDeletionCutComplex_facet_iff twisted hn d).mpr
    ⟨hd, Or.inr (Or.inl ⟨j, hempty, by omega, i, hblocked⟩)⟩).prop⟩

private theorem disjoint_diagonals_face (i j : Fin n) (b c : Bool)
    (hij : i ≠ j) (hisj : next i ≠ j) (hjsi : next j ≠ i) :
    let d : Finset (Vertex n) :=
      {(i, b), diagonalEnd twisted i b, (j, c), diagonalEnd twisted j c}
    d.card = 4 ∧ d ∈ fourDeletionCutComplex twisted hn := by
  let r := blockedRail twisted i b
  let s := blockedRail twisted j c
  let d : Finset (Vertex n) := {(i, b), (next i, r), (j, c), (next j, s)}
  have hi := next_ne (by omega : 2 ≤ n) i
  have hj := next_ne (by omega : 2 ≤ n) j
  have hs : next i ≠ next j := fun h => hij (add_right_cancel h)
  have hd : d.card = 4 := Finset.card_eq_four.mpr
    ⟨_, _, _, _, by simp [hi.symm], by simp [hij], by simp [hjsi.symm],
      by simp [hisj], by simp [hs], by simp [hj.symm], rfl⟩
  have hleft (a : Bool) : (i, a) ∈ d ↔ a = b := by
    simp [d, Prod.mk.injEq, hi.symm, hij, hjsi.symm]
  have hright (a : Bool) : (next i, a) ∈ d ↔ a = r := by
    simp [d, Prod.mk.injEq, hi, hisj, hs]
  have hleft' (a : Bool) : (j, a) ∈ d ↔ a = c := by
    simp [d, Prod.mk.injEq, hij.symm, hisj.symm, hj.symm]
  have hright' (a : Bool) : (next j, a) ∈ d ↔ a = s := by
    simp [d, Prod.mk.injEq, hjsi, hs.symm, hj]
  have hempty : emptyColumns d = ∅ := by
    ext k
    rw [empty_iff]
    simp only [Finset.notMem_empty, iff_false]
    by_cases hki : k = i
    · subst k
      cases b <;> simp [hleft]
    by_cases hkis : k = next i
    · subst k
      cases r <;> simp [hright]
    by_cases hkj : k = j
    · subst k
      cases c <;> simp [hleft']
    by_cases hkjs : k = next j
    · subst k
      cases s <;> simp [hright']
    simp [d, Prod.mk.injEq, hki, hkis, hkj, hkjs]
  have hcount := card_eq_card_singleDeletionColumns_add_twice_card_emptyColumns d
  rw [hd, hempty, Finset.card_empty] at hcount
  exact ⟨hd, ((fourDeletionCutComplex_facet_iff twisted hn d).mpr
    ⟨hd, Or.inr (Or.inr ⟨hempty, by omega, i, j, hij,
      nonmatching_of_deleted_diagonal i b hleft hright,
      nonmatching_of_deleted_diagonal j c hleft' hright'⟩)⟩).prop⟩

/-- Evaluate the forward diagonal starting on physical rail b, followed
by the false-rail representative of column j. -/
def diagonalEvaluation (c : Cocycle twisted hn A) (i : Fin n) (b : Bool) (j : Fin n) : A :=
  c.eval (i, b) (diagonalEnd twisted i b) (j, false)

/-- The diagonal/rung tetrahedron equates the two choices of the third vertex. -/
theorem diagonalEvaluation_eq (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c)
    (i : Fin n) (b : Bool) (j : Fin n) (r : Bool) :
    diagonalEvaluation c i b j = c.eval (i, b) (diagonalEnd twisted i b) (j, r) := by
  cases r
  · rfl
  · by_cases hji : j = i
    · subst j
      exact (zero_outer hc (u := (i, b)) (w := (i, false)) rfl).trans
        (zero_outer hc (u := (i, b)) (w := (i, true)) rfl).symm
    by_cases hjs : j = next i
    · subst j
      exact (zero_last hc (v := diagonalEnd twisted i b) (w := (next i, false)) rfl).trans
        (zero_last hc (v := diagonalEnd twisted i b) (w := (next i, true)) rfl).symm
    obtain ⟨hcard, hface⟩ := rung_diagonal_face (twisted := twisted) (hn := hn) i j b hji hjs
    have h := c.closed (i, b) (diagonalEnd twisted i b) (j, false) (j, true) hcard hface
    rw [zero_last hc (u := diagonalEnd twisted i b) (v := (j, false)) (w := (j, true)) rfl,
      zero_last hc (u := (i, b)) (v := (j, false)) (w := (j, true)) rfl,
      sub_self, zero_add, sub_eq_zero] at h
    exact h.symm

/-- On a meeting pair of forward diagonals, the two evaluations are related
by a cyclic permutation of one ordered triangle. -/
theorem diagonalEvaluation_meet (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c)
    (i : Fin n) (b : Bool) :
    diagonalEvaluation c i b (next (next i)) =
      diagonalEvaluation c (next i) (blockedRail twisted i b) i := by
  let u : Vertex n := (i, b)
  let v := diagonalEnd twisted i b
  let w := diagonalEnd twisted (next i) (blockedRail twisted i b)
  calc
    _ = c.eval u v w := diagonalEvaluation_eq c hc i b _ w.2
    _ = c.eval v w u := (c.cycle u v w).symm
    _ = _ := (diagonalEvaluation_eq c hc (next i) v.2 i b).symm

/-- The oriented boundary on two column-disjoint forward diagonals gives the
skew identity for their cyclic column differences. -/
theorem diagonalEvaluation_skew_disjoint (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c)
    (i j : Fin n) (hij : i ≠ j) (hisj : next i ≠ j) (hjsi : next j ≠ i) (b r : Bool) :
    (diagonalEvaluation c i b (next j) - diagonalEvaluation c i b j) +
      (diagonalEvaluation c j r (next i) - diagonalEvaluation c j r i) = 0 := by
  let u : Vertex n := (i, b)
  let v := diagonalEnd twisted i b
  let w : Vertex n := (j, r)
  let x := diagonalEnd twisted j r
  obtain ⟨hcard, hface⟩ :=
    disjoint_diagonals_face (twisted := twisted) (hn := hn) i j b r hij hisj hjsi
  have h := c.closed u v w x hcard hface
  calc
    _ = (c.eval u v x - c.eval u v w) + (c.eval w x v - c.eval w x u) := by
      rw [diagonalEvaluation_eq c hc i b (next j) x.2, diagonalEvaluation_eq c hc i b j r,
        diagonalEvaluation_eq c hc j r (next i) v.2, diagonalEvaluation_eq c hc j r i b]
      rfl
    _ = c.eval v w x - c.eval u w x + c.eval u v x - c.eval u v w := by
      rw [c.cycle v w x, c.cycle u w x]
      simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    _ = 0 := h

private theorem diagonalEvaluation_endpoints (c : Cocycle twisted hn A)
    (hc : RepeatedColumnZero c) (i : Fin n) (b : Bool) :
    diagonalEvaluation c i b i = 0 ∧ diagonalEvaluation c i b (next i) = 0 :=
  ⟨zero_outer hc (u := (i, b)) (w := (i, false)) rfl,
    zero_last hc (v := diagonalEnd twisted i b) (w := (next i, false)) rfl⟩

private theorem diagonalEvaluation_meet_of_nonadj (c : Cocycle twisted hn A)
    (hc : RepeatedColumnZero c)
    (i : Fin n) (b r : Bool)
    (h : ¬ (rowGraph n twisted (by omega)).Adj (i, b) (next i, r)) :
    diagonalEvaluation c i b (next (next i)) = diagonalEvaluation c (next i) r i := by
  have hr : r = blockedRail twisted i b := by
    apply Bool.eq_not_iff.mpr
    intro he
    exact h (Or.inr (Or.inl ⟨rfl, he⟩))
  subst r
  exact diagonalEvaluation_meet c hc i b

/-- The difference at the first pair of meeting boundaries, oriented by the
propagated true rail minus the propagated false rail. -/
def meetingDifference (c : Cocycle twisted hn A) : A :=
  diagonalEvaluation c 0 true (next (next 0)) -
    diagonalEvaluation c 0 false (next (next 0))

/-- The signed difference off the endpoint columns is independent of the
forward boundary and of the third column. -/
theorem diagonalEvaluation_signed_difference (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c)
    (i j : Fin n) (hji : j ≠ i) (hjs : j ≠ next i) :
    diagonalEvaluation c i (diagonalRow i true) j -
      diagonalEvaluation c i (diagonalRow i false) j = meetingDifference c :=
  diagonal_evaluation_signed_difference hn twisted (diagonalEvaluation c)
    (diagonalEvaluation_skew_disjoint c hc) (diagonalEvaluation_meet_of_nonadj c hc) i j hji hjs

private theorem diagonalEvaluation_eq_rails_of_difference_zero
    (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c) (hx : meetingDifference c = 0)
    (i j : Fin n) (b : Bool) :
    diagonalEvaluation c i b j = diagonalEvaluation c i false j := by
  cases b
  · rfl
  by_cases hji : j = i
  · simp [hji, (diagonalEvaluation_endpoints c hc i true).1,
      (diagonalEvaluation_endpoints c hc i false).1]
  by_cases hjs : j = next i
  · simp [hjs, (diagonalEvaluation_endpoints c hc i true).2,
      (diagonalEvaluation_endpoints c hc i false).2]
  have h := sub_eq_zero.mp ((diagonalEvaluation_signed_difference c hc i j hji hjs).trans hx)
  by_cases hi : i.val % 2 = 0
  · simpa [diagonalRow, hi] using h
  · simpa [diagonalRow, hi] using h.symm

/-- In the odd seam, the normalized diagonal evaluation depends only on
the boundary and the third column. -/
theorem diagonalEvaluation_eq_rails (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c)
    (hOdd : ¬ Allowed n twisted) (i j : Fin n) (b : Bool) :
    diagonalEvaluation c i b j = diagonalEvaluation c i false j := by
  have he := diagonal_evaluation_row_independent hn twisted hOdd (diagonalEvaluation c)
    (diagonalEvaluation_endpoints c hc) (diagonalEvaluation_skew_disjoint c hc)
    (diagonalEvaluation_meet_of_nonadj c hc)
  cases b
  · rfl
  · exact he i j

private theorem diagonalEvaluation_skew_of_row_independent (c : Cocycle twisted hn A)
    (hc : RepeatedColumnZero c)
    (hrows : ∀ i j b, diagonalEvaluation c i b j = diagonalEvaluation c i false j)
    (i j : Fin n) :
    (diagonalEvaluation c i false (next j) - diagonalEvaluation c i false j) +
      (diagonalEvaluation c j false (next i) - diagonalEvaluation c j false i) = 0 := by
  have endpoint := diagonalEvaluation_endpoints c hc
  have consecutive (k : Fin n) :
      (diagonalEvaluation c k false (next (next k)) - diagonalEvaluation c k false (next k)) +
        (diagonalEvaluation c (next k) false (next k) - diagonalEvaluation c (next k) false k) =
        0 := by
    rw [(endpoint k false).2, (endpoint (next k) false).1, sub_zero, zero_sub,
      diagonalEvaluation_meet c hc k false, hrows]
    exact add_neg_cancel _
  by_cases hij : i = j
  · subst j
    simp [(endpoint i false).1, (endpoint i false).2]
  by_cases hf : next i = j
  · subst j
    exact consecutive i
  by_cases hb : next j = i
  · subst i
    rw [add_comm]
    exact consecutive j
  exact diagonalEvaluation_skew_disjoint c hc i j hij hf hb false false

/-- The simplicial coboundary on an ordered triangle uses the signs
of the three omitted vertices in order. -/
def edgeCoboundary {V : Type*} (B : V → V → A) (u v w : V) : A :=
  B v w - B u w + B u v

/-- Subtracting the coboundary of an alternating edge evaluation preserves
the cocycle law. -/
def subCoboundary (c : Cocycle twisted hn A) (B : Vertex n → Vertex n → A)
    (hdiag : ∀ u, B u u = 0) (hanti : ∀ u v, B u v = -B v u) :
    Cocycle twisted hn A where
  eval u v w := c.eval u v w - edgeCoboundary B u v w
  swap u v w := by
    rw [c.swap]
    unfold edgeCoboundary
    rw [hanti v u]
    abel
  cycle u v w := by
    rw [c.cycle]
    unfold edgeCoboundary
    rw [hanti w u, hanti v u]
    abel
  degenerate u v := by simp [edgeCoboundary, hdiag, c.degenerate]
  closed u v w x hcard hface := by
    calc
      _ = c.eval v w x - c.eval u w x + c.eval u v x - c.eval u v w := by
        unfold edgeCoboundary
        abel
      _ = 0 := c.closed u v w x hcard hface

private theorem eval_zero_of_auxEdge (c : Cocycle twisted hn A)
    (h : ∀ u v w, (fourDeletionAuxGraph twisted hn).Adj u v → c.eval u v w = 0)
    {u v w : Vertex n} (haux : fourDeletionHasAuxEdge twisted hn {u, v, w}) :
    c.eval u v w = 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := haux
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  have huv (e : (fourDeletionAuxGraph twisted hn).Adj u v) := h u v w e
  have hvw (e : (fourDeletionAuxGraph twisted hn).Adj v w) :=
    (c.cycle u v w).symm.trans (h v w u e)
  have hwu (e : (fourDeletionAuxGraph twisted hn).Adj w u) :=
    (c.cycle u v w).symm.trans ((c.cycle v w u).symm.trans (h w u v e))
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact (hab.ne rfl).elim
    | exact huv hab
    | exact huv hab.symm
    | exact hvw hab
    | exact hvw hab.symm
    | exact hwu hab
    | exact hwu hab.symm

private theorem exists_column_primitive_on_auxEdge_of_row_independent
    (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c)
    (hrows : ∀ i j b, diagonalEvaluation c i b j = diagonalEvaluation c i false j) :
    ∃ B : Fin n → Fin n → A, ∃ (hdiag : ∀ i, B i i = 0) (hanti : ∀ i j, B i j = -B j i),
      let c' := subCoboundary c (fun u v => B u.1 v.1) (fun u => hdiag u.1)
        (fun u v => hanti u.1 v.1)
      ∀ u v w, fourDeletionHasAuxEdge twisted hn {u, v, w} → c'.eval u v w = 0 := by
  obtain ⟨B, hdiag, hanti, hprim⟩ := exists_alternating_column_primitive
    (fun i => diagonalEvaluation c i false)
    (fun i => diagonalEvaluation_endpoints c hc i false)
    (diagonalEvaluation_skew_of_row_independent c hc hrows)
  let c' := subCoboundary c (fun u v => B u.1 v.1) (fun u => hdiag u.1)
    (fun u v => hanti u.1 v.1)
  have forward (i : Fin n) (b : Bool) (w : Vertex n) :
      c.eval (i, b) (diagonalEnd twisted i b) w = B (next i) w.1 - B i w.1 + B i (next i) :=
    (diagonalEvaluation_eq c hc i b w.1 w.2).symm.trans
      ((hrows i w.1 b).trans (hprim i w.1).symm)
  have edge_zero (u v w : Vertex n) (h : (fourDeletionAuxGraph twisted hn).Adj u v) :
      c'.eval u v w = 0 := by
    change c.eval u v w - edgeCoboundary (fun a b : Vertex n => B a.1 b.1) u v w = 0
    rcases h with ⟨hcol, _⟩ | ⟨hcol, hrow⟩ | ⟨hcol, hrow⟩
    · change v.1 = u.1 at hcol
      simp [edgeCoboundary, hc u v w hcol.symm, hcol, hdiag]
    · have hv : v = diagonalEnd twisted u.1 u.2 := Prod.ext hcol hrow
      subst v
      exact sub_eq_zero.mpr (forward u.1 u.2 w)
    · have hu : u = diagonalEnd twisted v.1 v.2 := Prod.ext hcol hrow
      subst u
      rw [c.swap, forward v.1 v.2 w]
      change -(B (next v.1) w.1 - B v.1 w.1 + B v.1 (next v.1)) -
        (B v.1 w.1 - B (next v.1) w.1 + B (next v.1) v.1) = 0
      rw [hanti (next v.1) v.1]
      abel
  exact ⟨B, hdiag, hanti, fun _ _ _ => eval_zero_of_auxEdge c' edge_zero⟩

/-- In the odd seam, a column primitive kills every triangle containing an auxiliary edge. -/
theorem exists_column_primitive_on_auxEdge (c : Cocycle twisted hn A)
    (hc : RepeatedColumnZero c) (hOdd : ¬ Allowed n twisted) :
    ∃ B : Fin n → Fin n → A, ∃ (hdiag : ∀ i, B i i = 0) (hanti : ∀ i j, B i j = -B j i),
      let c' := subCoboundary c (fun u v => B u.1 v.1) (fun u => hdiag u.1)
        (fun u v => hanti u.1 v.1)
      ∀ u v w, fourDeletionHasAuxEdge twisted hn {u, v, w} → c'.eval u v w = 0 :=
  exists_column_primitive_on_auxEdge_of_row_independent c hc (diagonalEvaluation_eq_rails c hc hOdd)

private theorem eval_zero_of_neighborhood_completion (c : Cocycle twisted hn A)
    (haux : ∀ u v w, fourDeletionHasAuxEdge twisted hn {u, v, w} → c.eval u v w = 0)
    {u v w : Vertex n} (hcard : ({u, v, w} : Finset (Vertex n)).card = 3)
    (hface : ({u, v, w} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn) :
    c.eval u v w = 0 := by
  let s : Finset (Vertex n) := {u, v, w}
  by_cases hs : fourDeletionHasAuxEdge twisted hn s
  · exact haux u v w hs
  obtain ⟨x, hx, hfacet, _, _, _, hothers⟩ :=
    triangle_neighborhood_completion twisted hn hcard hface hs
  have ht : ({u, v, w, x} : Finset (Vertex n)) = insert x s := by
    ext a
    simp [s, or_left_comm, or_comm]
  have hboundary := c.closed u v w x
    (by rw [ht, Finset.card_insert_of_notMem hx, hcard]) (ht ▸ hfacet.prop)
  have other (a b : Vertex n) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
      c.eval a b x = 0 := by
    apply haux
    apply hothers
    · intro t hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem ha
      · exact Finset.mem_insert_of_mem hb
      · exact Finset.mem_insert_self _ _
    · exact Finset.card_eq_three.mpr ⟨a, b, x, hab,
        fun he => hx (he ▸ ha), fun he => hx (he ▸ hb), rfl⟩
    · intro he
      apply hx
      rw [← he]
      simp
  have hne : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
    simp only [Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton] at hcard
    split_ifs at hcard <;> simp_all
  rw [other v w (by simp [s]) (by simp [s]) hne.2.2,
    other u w (by simp [s]) (by simp [s]) hne.2.1,
    other u v (by simp [s]) (by simp [s]) hne.1] at hboundary
  simpa using hboundary

private theorem exists_column_primitive_on_faces_of_row_independent
    (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c)
    (hrows : ∀ i j b, diagonalEvaluation c i b j = diagonalEvaluation c i false j) :
    ∃ B : Fin n → Fin n → A, (∀ i, B i i = 0) ∧ (∀ i j, B i j = -B j i) ∧
      ∀ u v w, ({u, v, w} : Finset (Vertex n)).card = 3 →
        ({u, v, w} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn →
        c.eval u v w = edgeCoboundary B u.1 v.1 w.1 := by
  obtain ⟨B, hdiag, hanti, haux⟩ :=
    exists_column_primitive_on_auxEdge_of_row_independent c hc hrows
  let c' := subCoboundary c (fun u v => B u.1 v.1) (fun u => hdiag u.1)
    (fun u v => hanti u.1 v.1)
  exact ⟨B, hdiag, hanti, fun _ _ _ hcard hface =>
    sub_eq_zero.mp (eval_zero_of_neighborhood_completion c' haux hcard hface)⟩

/-- Every normalized triangle cocycle in the odd seam is the pullback of a
column edge coboundary on all three-element faces of the four-deletion complex. -/
theorem exists_column_primitive_on_faces (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c)
    (hOdd : ¬ Allowed n twisted) :
    ∃ B : Fin n → Fin n → A, (∀ i, B i i = 0) ∧ (∀ i j, B i j = -B j i) ∧
      ∀ u v w, ({u, v, w} : Finset (Vertex n)).card = 3 →
        ({u, v, w} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn →
        c.eval u v w = edgeCoboundary B u.1 v.1 w.1 :=
  exists_column_primitive_on_faces_of_row_independent c hc (diagonalEvaluation_eq_rails c hc hOdd)

/-- For either seam, a normalized cocycle with zero meeting difference has
an alternating edge primitive on all triangle faces. -/
theorem exists_edge_primitive_of_meetingDifference_zero
    (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c) (hx : meetingDifference c = 0) :
    ∃ E : Vertex n → Vertex n → A, (∀ u, E u u = 0) ∧ (∀ u v, E u v = -E v u) ∧
      ∀ u v w, ({u, v, w} : Finset (Vertex n)).card = 3 →
        ({u, v, w} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn →
        c.eval u v w = edgeCoboundary E u v w := by
  obtain ⟨B, hdiag, hanti, hprim⟩ := exists_column_primitive_on_faces_of_row_independent c hc
    (diagonalEvaluation_eq_rails_of_difference_zero c hc hx)
  exact ⟨fun u v => B u.1 v.1, fun u => hdiag u.1, fun u v => hanti u.1 v.1, hprim⟩

/-- The signed evaluation of the four ordered triangle faces of a tetrahedron. -/
def boundaryValue (c : Cocycle twisted hn A) (u v w x : Vertex n) : A :=
  c.eval v w x - c.eval u w x + c.eval u v x - c.eval u v w

private theorem boundaryValue_rotate_pairs (c : Cocycle twisted hn A) (u v w x : Vertex n) :
    boundaryValue c w x u v = boundaryValue c u v w x := by
  unfold boundaryValue
  rw [c.cycle x u v, c.cycle w u v, ← c.cycle u w x, ← c.cycle v w x]
  abel

private theorem boundaryValue_diagonal_rung (c : Cocycle twisted hn A)
    (i j : Fin n) (b r s : Bool) (hrs : r ≠ s) (hji : j ≠ i) (hjs : j ≠ next i) :
    boundaryValue c (i, b) (diagonalEnd twisted i b) (j, r) (j, s) = 0 := by
  obtain ⟨hd, hf⟩ := rung_diagonal_face (twisted := twisted) (hn := hn) i j b hji hjs
  have he : ({(i, b), diagonalEnd twisted i b, (j, false), (j, true)} : Finset (Vertex n)) =
      {(i, b), diagonalEnd twisted i b, (j, r), (j, s)} := by
    ext z
    cases r <;> cases s <;> simp_all [or_comm]
  exact c.closed _ _ _ _ (he ▸ hd) (he ▸ hf)

private theorem boundaryValue_rung_diagonal (c : Cocycle twisted hn A)
    (i j : Fin n) (b r s : Bool) (hrs : r ≠ s) (hji : j ≠ i) (hjs : j ≠ next i) :
    boundaryValue c (j, r) (j, s) (i, b) (diagonalEnd twisted i b) = 0 := by
  rw [boundaryValue_rotate_pairs]
  exact boundaryValue_diagonal_rung c i j b r s hrs hji hjs

private theorem boundaryValue_disjoint_diagonals (c : Cocycle twisted hn A)
    (i j : Fin n) (b r : Bool) (hij : i ≠ j) (hisj : next i ≠ j) (hjsi : next j ≠ i) :
    boundaryValue c (i, b) (diagonalEnd twisted i b) (j, r) (diagonalEnd twisted j r) = 0 := by
  obtain ⟨hd, hf⟩ := disjoint_diagonals_face (twisted := twisted) (hn := hn) i j b r hij hisj hjsi
  exact c.closed _ _ _ _ hd hf

private theorem boundaryValue_nonadjacent_rungs (c : Cocycle twisted hn A)
    (i j : Fin n) (b b' r r' : Bool) (hb : b ≠ b') (hr : r ≠ r')
    (hij : i ≠ j) (hisj : next i ≠ j) (hjsi : next j ≠ i) :
    boundaryValue c (i, b) (i, b') (j, r) (j, r') = 0 := by
  let d : Finset (Vertex n) := {(i, b), (i, b'), (j, r), (j, r')}
  have hd : d.card = 4 := Finset.card_eq_four.mpr
    ⟨_, _, _, _, by simp [hb], by simp [hij], by simp [hij],
      by simp [hij], by simp [hij], by simp [hr], rfl⟩
  have he : emptyColumns d = {i, j} := by
    ext k
    rw [empty_iff]
    cases b <;> cases b' <;> cases r <;> cases r' <;>
      simp_all [d, Prod.mk.injEq, or_comm]
  have hcount := card_eq_card_singleDeletionColumns_add_twice_card_emptyColumns d
  rw [hd, he, Finset.card_pair hij] at hcount
  have hf := (fourDeletionCutComplex_facet_iff twisted hn d).mpr
    ⟨hd, Or.inl ⟨i, j, hij, he, by omega, hisj, hjsi⟩⟩
  exact c.closed _ _ _ _ hd hf.prop

/-- The oriented square traverses the left rung, the second forward
diagonal, the reversed right rung, and the reversed first diagonal. -/
private def squareBoundaryValue (c : Cocycle twisted hn A)
    (a₀ a₁ b₀ b₁ x y : Vertex n) : A :=
  boundaryValue c a₀ a₁ x y + boundaryValue c a₁ b₁ x y -
    boundaryValue c b₀ b₁ x y - boundaryValue c a₀ b₀ x y

private theorem square_wedge_boundary (c : Cocycle twisted hn A)
    (a₀ a₁ b₀ b₁ p₀ p₁ q₀ q₁ : Vertex n) :
    squareBoundaryValue c a₀ a₁ b₀ b₁ p₀ p₁ +
      squareBoundaryValue c a₀ a₁ b₀ b₁ p₁ q₁ -
      squareBoundaryValue c a₀ a₁ b₀ b₁ q₀ q₁ -
      squareBoundaryValue c a₀ a₁ b₀ b₁ p₀ q₀ = 0 := by
  unfold squareBoundaryValue boundaryValue
  abel

private theorem next_steps_distinct (i : Fin n) (h : 5 ≤ n) :
    let j := next i
    let k := next j
    let l := next k
    (i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ i ≠ next l) ∧
      (j ≠ k ∧ j ≠ l ∧ j ≠ next l) ∧ (k ≠ l ∧ k ≠ next l) := by
  have hs (p q : ℕ) (hpq : p < q) (hq : q ≤ 4) :
      i + Fin.ofNat n p ≠ i + Fin.ofNat n q := by
    intro he
    have hv := congrArg Fin.val (add_left_cancel he)
    simp [Nat.mod_eq_of_lt (by omega : p < n), Nat.mod_eq_of_lt (by omega : q < n),
      Nat.ne_of_lt hpq] at hv
  have succ (p : ℕ) (hp : p < n) :
      next (i + Fin.ofNat n p) = i + Fin.ofNat n (p + 1) := by
    change (i + Fin.ofNat n p) + Fin.ofNat n 1 = i + Fin.ofNat n (p + 1)
    rw [add_assoc, Fin.add_ofNat]
    simp [Nat.mod_eq_of_lt hp]
  have h₀ : i + Fin.ofNat n 0 = i := by simp
  have h₁ : next i = i + Fin.ofNat n 1 := rfl
  have h₂ : next (next i) = i + Fin.ofNat n 2 := by rw [h₁, succ 1 (by omega)]
  have h₃ : next (next (next i)) = i + Fin.ofNat n 3 := by rw [h₂, succ 2 (by omega)]
  have h₄ : next (next (next (next i))) = i + Fin.ofNat n 4 := by rw [h₃, succ 3 (by omega)]
  dsimp only
  rw [h₄, h₃, h₂, h₁]
  exact ⟨⟨by simpa only [h₀] using hs 0 1 (by decide) (by decide),
      by simpa only [h₀] using hs 0 2 (by decide) (by decide),
      by simpa only [h₀] using hs 0 3 (by decide) (by decide),
      by simpa only [h₀] using hs 0 4 (by decide) (by decide)⟩,
    ⟨hs 1 2 (by decide) (by decide), hs 1 3 (by decide) (by decide),
      hs 1 4 (by decide) (by decide)⟩,
    ⟨hs 2 3 (by decide) (by decide), hs 2 4 (by decide) (by decide)⟩⟩

omit [NeZero n] in
private theorem blockedRail_apply_twice (i : Fin n) (b : Bool) :
    blockedRail twisted i (blockedRail twisted i b) = b := by
  by_cases h : i.val + 1 = n ∧ twisted = true <;> simp [blockedRail, nextRail, h]

omit [NeZero n] in
private theorem blockedRail_not (i : Fin n) (b : Bool) :
    blockedRail twisted i (!b) = !blockedRail twisted i b := by
  by_cases h : i.val + 1 = n ∧ twisted = true <;> simp [blockedRail, nextRail, h]

/-- The oriented prism cycle over the two triangles of meeting diagonals
starting in column zero. Each entry consists of its positive-sign flag
and its ordered vertices. The true-rail triangle has positive sign. -/
def meetingCycle (twisted : Bool) (n : ℕ) [NeZero n] :
    List (Bool × Vertex n × Vertex n × Vertex n) :=
  let a : Vertex n := (0, true)
  let p : Vertex n := (0, false)
  let b := diagonalEnd twisted a.1 a.2
  let q := diagonalEnd twisted p.1 p.2
  let c := diagonalEnd twisted b.1 b.2
  let r := diagonalEnd twisted q.1 q.2
  [(true, a, b, c), (false, p, q, r),
    (true, a, p, q), (false, a, b, q),
    (false, a, p, r), (true, a, c, r),
    (true, b, q, r), (false, b, c, r)]

/-- Evaluation of an ordered triangle cochain on the signed prism. -/
def meetingCycleValue (twisted : Bool) (f : Vertex n → Vertex n → Vertex n → A) : A :=
  ((meetingCycle twisted n).map fun (positive, u, v, w) =>
    if positive then f u v w else -f u v w).sum

/-- Every term of the prism is an actual triangle face. -/
theorem meetingCycle_faces (twisted : Bool) (hn : 5 ≤ n) :
    ∀ (t : Bool × Vertex n × Vertex n × Vertex n), t ∈ meetingCycle twisted n →
      ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Vertex n)).card = 3 ∧
      ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn := by
  let a : Vertex n := (0, true)
  let p : Vertex n := (0, false)
  let b := diagonalEnd twisted a.1 a.2
  let q := diagonalEnd twisted p.1 p.2
  let c := diagonalEnd twisted b.1 b.2
  let r := diagonalEnd twisted q.1 q.2
  have hb : q.2 = !b.2 := by
    simpa only [a, p, b, q, diagonalEnd, Bool.not_true] using
      (blockedRail_not (twisted := twisted) (0 : Fin n) true)
  have hc : r.2 = !c.2 := by
    change blockedRail twisted b.1 q.2 = !blockedRail twisted b.1 b.2
    rw [hb, blockedRail_not]
  obtain ⟨⟨hab, hac, _, _⟩, ⟨hbc, _, _⟩, _, _⟩ := next_steps_distinct (0 : Fin n) hn
  have rung (u v w : Vertex n) (hcol : v.1 = u.1) (hrow : v.2 = !u.2) :
      fourDeletionHasAuxEdge twisted hn {u, v, w} :=
    ⟨u, by simp, v, by simp, Or.inl ⟨hcol, hrow⟩⟩
  have forward (u w : Vertex n) :
      fourDeletionHasAuxEdge twisted hn {u, diagonalEnd twisted u.1 u.2, w} :=
    ⟨u, by simp, diagonalEnd twisted u.1 u.2, by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have face (u v w : Vertex n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (h : fourDeletionHasAuxEdge twisted hn {u, v, w}) :
      ({u, v, w} : Finset (Vertex n)).card = 3 ∧
        ({u, v, w} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn := by
    have hd := Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩
    exact ⟨hd, triangle_face_of_auxEdge twisted hn hd h⟩
  have hbr : b ≠ q := fun he => by
    have h := congrArg Prod.snd he
    rw [hb] at h
    cases b.2 <;> simp_all
  have hcr : c ≠ r := fun he => by
    have h := congrArg Prod.snd he
    rw [hc] at h
    cases c.2 <;> simp_all
  intro t ht
  change t ∈ [(true, a, b, c), (false, p, q, r), (true, a, p, q), (false, a, b, q),
    (false, a, p, r), (true, a, c, r), (true, b, q, r), (false, b, c, r)] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact face a b c (fun h => hab (congrArg Prod.fst h))
      (fun h => hac (congrArg Prod.fst h)) (fun h => hbc (congrArg Prod.fst h)) (forward a c)
  · exact face p q r (fun h => hab (congrArg Prod.fst h))
      (fun h => hac (congrArg Prod.fst h)) (fun h => hbc (congrArg Prod.fst h)) (forward p r)
  · exact face a p q (by simp [a, p]) (fun h => hab (congrArg Prod.fst h))
      (fun h => hab (congrArg Prod.fst h)) (rung a p q rfl rfl)
  · exact face a b q (fun h => hab (congrArg Prod.fst h))
      (fun h => hab (congrArg Prod.fst h)) hbr (forward a q)
  · exact face a p r (by simp [a, p]) (fun h => hac (congrArg Prod.fst h))
      (fun h => hac (congrArg Prod.fst h)) (rung a p r rfl rfl)
  · exact face a c r (fun h => hac (congrArg Prod.fst h))
      (fun h => hac (congrArg Prod.fst h)) hcr
      ⟨c, by simp, r, by simp, Or.inl ⟨rfl, hc⟩⟩
  · exact face b q r hbr (fun h => hbc (congrArg Prod.fst h))
      (fun h => hbc (congrArg Prod.fst h)) (rung b q r rfl hb)
  · exact face b c r (fun h => hbc (congrArg Prod.fst h))
      (fun h => hbc (congrArg Prod.fst h)) hcr (forward b r)

/-- Every oriented edge cancels in the prism boundary, tested against
arbitrary edge evaluations. -/
theorem meetingCycle_boundary_zero (twisted : Bool) (E : Vertex n → Vertex n → A) :
    meetingCycleValue twisted (edgeCoboundary E) = 0 := by
  have cancel (a b c p q r : Vertex n) :
      edgeCoboundary E a b c + (-edgeCoboundary E p q r +
        (edgeCoboundary E a p q + (-edgeCoboundary E a b q +
        (-edgeCoboundary E a p r + (edgeCoboundary E a c r +
        (edgeCoboundary E b q r + (-edgeCoboundary E b c r + 0))))))) = 0 := by
    unfold edgeCoboundary
    abel
  exact cancel _ _ _ _ _ _

/-- On a normalized cocycle the prism evaluates to the common signed
difference because its six side triangles repeat a column. -/
theorem meetingCycleValue_eq_difference (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c) :
    meetingCycleValue twisted c.eval = meetingDifference c := by
  let a : Vertex n := (0, true)
  let p : Vertex n := (0, false)
  let b := diagonalEnd twisted a.1 a.2
  let q := diagonalEnd twisted p.1 p.2
  let v := diagonalEnd twisted b.1 b.2
  let r := diagonalEnd twisted q.1 q.2
  change c.eval a b v + (-c.eval p q r +
    (c.eval a p q + (-c.eval a b q + (-c.eval a p r +
    (c.eval a v r + (c.eval b q r + (-c.eval b v r + 0))))))) = _
  rw [hc a p q rfl, zero_last hc (v := b) (w := q) rfl, hc a p r rfl,
    zero_last hc (v := v) (w := r) rfl, hc b q r rfl, zero_last hc (v := v) (w := r) rfl]
  simp only [neg_zero, add_zero, ← sub_eq_add_neg]
  exact congrArg₂ (· - ·)
    (diagonalEvaluation_eq c hc 0 true (next (next 0)) v.2).symm
    (diagonalEvaluation_eq c hc 0 false (next (next 0)) r.2).symm

/-- The cycle evaluation is the exact obstruction to a normalized cocycle
having an alternating edge primitive, for either seam. -/
theorem meetingCycleValue_eq_zero_iff (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c) :
    meetingCycleValue twisted c.eval = 0 ↔
      ∃ E : Vertex n → Vertex n → A, (∀ u, E u u = 0) ∧ (∀ u v, E u v = -E v u) ∧
        ∀ u v w, ({u, v, w} : Finset (Vertex n)).card = 3 →
          ({u, v, w} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn →
          c.eval u v w = edgeCoboundary E u v w := by
  constructor
  · rw [meetingCycleValue_eq_difference c hc]
    exact exists_edge_primitive_of_meetingDifference_zero c hc
  · rintro ⟨E, _, _, hE⟩
    rw [show meetingCycleValue twisted c.eval = meetingCycleValue twisted (edgeCoboundary E) by
      unfold meetingCycleValue
      congr 1
      apply List.map_congr_left
      intro t ht
      obtain ⟨hd, hf⟩ := meetingCycle_faces twisted hn t ht
      rcases t with ⟨positive, u, v, w⟩
      simp only [hE u v w hd hf]]
    exact meetingCycle_boundary_zero twisted E

/-- Although the two adjacent rungs do not form a cut, closure on the
fifteen other terms of the two-square wedge forces closure on this boundary. -/
theorem adjacent_rungs_boundary_zero (c : Cocycle twisted hn A) (j : Fin n) :
    boundaryValue c (j, false) (j, true) (next j, false) (next j, true) = 0 := by
  let i := prev j
  have hij : next i = j := next_prev j
  let k := next j
  let l := next k
  obtain ⟨⟨hij', hik, hil, hilt⟩, ⟨hjk, hjl, hjlt⟩, hkl, _⟩ := next_steps_distinct i hn
  rw [hij] at hij' hik hil hilt hjk hjl hjlt hkl
  let a₀ := blockedRail twisted i false
  let a₁ := blockedRail twisted i true
  let d₀ := blockedRail twisted k false
  let d₁ := blockedRail twisted k true
  have ha : a₀ ≠ a₁ := fun he => by
    have := congrArg (blockedRail twisted i) he
    simp [a₀, a₁, blockedRail_apply_twice] at this
  have hd : d₀ ≠ d₁ := fun he => by
    have := congrArg (blockedRail twisted k) he
    simp [d₀, d₁, blockedRail_apply_twice] at this
  have left (b : Bool) : diagonalEnd twisted i (blockedRail twisted i b) = (j, b) := by
    simp [diagonalEnd, hij, blockedRail_apply_twice]
  have aa := boundaryValue_nonadjacent_rungs c i k a₀ a₁ false true ha (by decide)
    hik (hij ▸ hjk) (Ne.symm hil)
  have ad := boundaryValue_nonadjacent_rungs c i l a₀ a₁ d₀ d₁ ha hd
    hil (hij ▸ hjl) (Ne.symm hilt)
  have bd := boundaryValue_nonadjacent_rungs c j l false true d₀ d₁ (by decide) hd
    hjl hkl (Ne.symm hjlt)
  have ak (b : Bool) :=
    boundaryValue_rung_diagonal c k i b a₀ a₁ ha hik hil
  have bk (b : Bool) :=
    boundaryValue_rung_diagonal c k j b false true (by decide) hjk hjl
  have ik (b r : Bool) := boundaryValue_disjoint_diagonals c i k (blockedRail twisted i b) r
    hik (by rwa [hij]) (Ne.symm hil)
  have ic (b : Bool) := boundaryValue_diagonal_rung c i k (blockedRail twisted i b) false true
    (by decide) hik.symm (by rw [hij]; exact hjk.symm)
  have id (b : Bool) := boundaryValue_diagonal_rung c i l (blockedRail twisted i b) d₀ d₁
    hd hil.symm (by rw [hij]; exact hjl.symm)
  have h := square_wedge_boundary c (i, a₀) (i, a₁) (j, false) (j, true)
    (k, false) (k, true) (l, d₀) (l, d₁)
  unfold squareBoundaryValue at h
  have right (b : Bool) : diagonalEnd twisted k b = (l, blockedRail twisted k b) := rfl
  simp only [left, right] at ik ic id ak bk
  rw [aa, ad, bd, ak true, ak false, bk true, bk false, ik true true, ik false true,
    ik true false, ik false false, ic true, ic false, id true, id false] at h
  simpa using h

private theorem two_rungs_boundary_zero (c : Cocycle twisted hn A) (i j : Fin n) (hne : i ≠ j) :
    boundaryValue c (i, false) (i, true) (j, false) (j, true) = 0 := by
  by_cases h : next i = j
  · subst j
    exact adjacent_rungs_boundary_zero c i
  by_cases h' : next j = i
  · subst i
    rw [← boundaryValue_rotate_pairs]
    exact adjacent_rungs_boundary_zero c j
  exact boundaryValue_nonadjacent_rungs c i j false true false true
    (by decide) (by decide) hne h h'

private def coneEdge (c : Cocycle twisted hn A) (i j : Fin n) (b r : Bool) : A :=
  c.eval (i, false) (i, b) (j, r) -
    (if r then c.eval (i, false) (j, false) (j, true) else 0)

/-- On each two-column simplex, cone from the false vertex of the lower
column and add the vertex correction that sets the upper rung to zero.
The edge evaluations agree on common rungs. -/
def normalizingEdge (c : Cocycle twisted hn A) (u v : Vertex n) : A :=
  if u.1 < v.1 then coneEdge c u.1 v.1 u.2 v.2
  else if v.1 < u.1 then -coneEdge c v.1 u.1 v.2 u.2 else 0

/-- The normalizing edge evaluation vanishes on repeated vertices. -/
theorem normalizingEdge_diag (c : Cocycle twisted hn A) (u : Vertex n) :
    normalizingEdge c u u = 0 := by simp [normalizingEdge]

/-- Reversing an edge negates its normalizing evaluation. -/
theorem normalizingEdge_anti (c : Cocycle twisted hn A) (u v : Vertex n) :
    normalizingEdge c u v = -normalizingEdge c v u := by
  rcases lt_trichotomy u.1 v.1 with h | h | h
  · simp [normalizingEdge, h, h.asymm]
  · simp [normalizingEdge, h]
  · simp [normalizingEdge, h, h.asymm]

private theorem normalizingEdge_rung (c : Cocycle twisted hn A) (i j : Fin n) (b : Bool) :
    c.eval (i, false) (i, true) (j, b) =
      edgeCoboundary (normalizingEdge c) (i, false) (i, true) (j, b) := by
  rcases lt_trichotomy i j with h | rfl | h
  · cases b <;> simp [edgeCoboundary, normalizingEdge, coneEdge, h, c.degenerate]
  · cases b
    · rw [c.cycle (i, false) (i, false) (i, true)]
      simp [edgeCoboundary, normalizingEdge, c.degenerate]
    · rw [← c.cycle (i, false) (i, true) (i, true)]
      simp [edgeCoboundary, normalizingEdge, c.degenerate]
  · rw [c.cycle (j, b) (i, false) (i, true)]
    cases b
    · simp [edgeCoboundary, normalizingEdge, coneEdge, h, h.asymm, c.degenerate]
    · have hb := two_rungs_boundary_zero c j i h.ne
      simp only [edgeCoboundary, normalizingEdge, h, h.asymm, lt_irrefl, ↓reduceIte,
        coneEdge, add_zero]
      calc
        _ = -(c.eval (j, false) (j, true) (i, true) -
            c.eval (j, false) (i, false) (i, true)) +
              c.eval (j, false) (j, true) (i, false) +
              boundaryValue c (j, false) (j, true) (i, false) (i, true) := by
          unfold boundaryValue
          abel
        _ = _ := by simp [hb, sub_neg_eq_add]

/-- Subtracting the two-column edge primitive normalizes the cocycle on
every triangle with a repeated column. -/
theorem repeatedColumnZero_sub_normalizingEdge (c : Cocycle twisted hn A) :
    RepeatedColumnZero
      (subCoboundary c (normalizingEdge c) (normalizingEdge_diag c) (normalizingEdge_anti c)) := by
  let d := subCoboundary c (normalizingEdge c) (normalizingEdge_diag c) (normalizingEdge_anti c)
  have h (i : Fin n) (w : Vertex n) : d.eval (i, false) (i, true) w = 0 :=
    sub_eq_zero.mpr (normalizingEdge_rung c i w.1 w.2)
  rintro ⟨i, b⟩ ⟨j, r⟩ w hij
  change i = j at hij
  subst j
  change d.eval (i, b) (i, r) w = 0
  cases b <;> cases r
  · exact d.degenerate _ w
  · exact h i w
  · rw [d.swap, h, neg_zero]
  · exact d.degenerate _ w

/-- In the odd seam, every triangle cocycle on the four-deletion ladder is
a coboundary on all triangle faces, with coefficients in any additive
commutative group. -/
theorem exists_edge_primitive_on_faces (c : Cocycle twisted hn A) (hOdd : ¬ Allowed n twisted) :
    ∃ E : Vertex n → Vertex n → A, (∀ u, E u u = 0) ∧ (∀ u v, E u v = -E v u) ∧
      ∀ u v w, ({u, v, w} : Finset (Vertex n)).card = 3 →
        ({u, v, w} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn →
        c.eval u v w = edgeCoboundary E u v w := by
  let d := subCoboundary c (normalizingEdge c) (normalizingEdge_diag c) (normalizingEdge_anti c)
  obtain ⟨B, hdiag, hanti, hprim⟩ :=
    exists_column_primitive_on_faces d (repeatedColumnZero_sub_normalizingEdge c) hOdd
  refine ⟨fun u v => normalizingEdge c u v + B u.1 v.1, ?_, ?_, ?_⟩
  · intro u
    simp [normalizingEdge_diag, hdiag]
  · intro u v
    change normalizingEdge c u v + B u.1 v.1 = -(normalizingEdge c v u + B v.1 u.1)
    rw [normalizingEdge_anti c u v, hanti u.1 v.1]
    abel
  · intro u v w hcard hf
    have h := hprim u v w hcard hf
    change c.eval u v w - edgeCoboundary (normalizingEdge c) u v w =
      edgeCoboundary B u.1 v.1 w.1 at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    simp only [edgeCoboundary]
    abel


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
