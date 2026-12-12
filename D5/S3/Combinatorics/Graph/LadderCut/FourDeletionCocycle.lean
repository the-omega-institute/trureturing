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

/-! The odd-seam elimination of a triangle cocycle on four-deletion faces. -/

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

private def diagonalEnd (twisted : Bool) (i : Fin n) (b : Bool) : Vertex n :=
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

/-- In the odd seam, the normalized diagonal evaluation depends only on
the boundary and the third column. -/
theorem diagonalEvaluation_eq_rails (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c)
    (hOdd : ¬ Allowed n twisted) (i j : Fin n) (b : Bool) :
    diagonalEvaluation c i b j = diagonalEvaluation c i false j := by
  have he := diagonal_evaluation_row_independent hn twisted hOdd (diagonalEvaluation c)
    (diagonalEvaluation_endpoints c hc) (diagonalEvaluation_skew_disjoint c hc)
    (by
      intro k a r h
      have hr : r = blockedRail twisted k a := by
        apply Bool.eq_not_iff.mpr
        intro he
        exact h (Or.inr (Or.inl ⟨rfl, he⟩))
      subst r
      exact diagonalEvaluation_meet c hc k a)
  cases b
  · rfl
  · exact he i j

private theorem diagonalEvaluation_skew_odd (c : Cocycle twisted hn A)
    (hc : RepeatedColumnZero c) (hOdd : ¬ Allowed n twisted) (i j : Fin n) :
    (diagonalEvaluation c i false (next j) - diagonalEvaluation c i false j) +
      (diagonalEvaluation c j false (next i) - diagonalEvaluation c j false i) = 0 := by
  have endpoint := diagonalEvaluation_endpoints c hc
  have consecutive (k : Fin n) :
      (diagonalEvaluation c k false (next (next k)) - diagonalEvaluation c k false (next k)) +
        (diagonalEvaluation c (next k) false (next k) - diagonalEvaluation c (next k) false k) =
        0 := by
    rw [(endpoint k false).2, (endpoint (next k) false).1, sub_zero, zero_sub,
      diagonalEvaluation_meet c hc k false, diagonalEvaluation_eq_rails c hc hOdd]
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

end BipartiteLadder.FourDeletionCocycle
