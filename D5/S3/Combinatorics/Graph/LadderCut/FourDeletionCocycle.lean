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

/-- Pulling back the alternating column primitive along the column
projection kills the cocycle on every triangle containing an auxiliary edge
in the odd seam. -/
theorem exists_column_primitive_on_auxEdge (c : Cocycle twisted hn A)
    (hc : RepeatedColumnZero c) (hOdd : ¬ Allowed n twisted) :
    ∃ B : Fin n → Fin n → A, ∃ (hdiag : ∀ i, B i i = 0) (hanti : ∀ i j, B i j = -B j i),
      let c' := subCoboundary c (fun u v => B u.1 v.1) (fun u => hdiag u.1)
        (fun u v => hanti u.1 v.1)
      ∀ u v w, fourDeletionHasAuxEdge twisted hn {u, v, w} → c'.eval u v w = 0 := by
  obtain ⟨B, hdiag, hanti, hprim⟩ := exists_alternating_column_primitive
    (fun i => diagonalEvaluation c i false)
    (fun i => diagonalEvaluation_endpoints c hc i false) (diagonalEvaluation_skew_odd c hc hOdd)
  let c' := subCoboundary c (fun u v => B u.1 v.1) (fun u => hdiag u.1)
    (fun u v => hanti u.1 v.1)
  have forward (i : Fin n) (b : Bool) (w : Vertex n) :
      c.eval (i, b) (diagonalEnd twisted i b) w = B (next i) w.1 - B i w.1 + B i (next i) :=
    (diagonalEvaluation_eq c hc i b w.1 w.2).symm.trans
      ((diagonalEvaluation_eq_rails c hc hOdd i w.1 b).trans (hprim i w.1).symm)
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

/-- Every normalized triangle cocycle in the odd seam is the pullback of a
column edge coboundary on all three-element faces of the four-deletion complex. -/
theorem exists_column_primitive_on_faces (c : Cocycle twisted hn A) (hc : RepeatedColumnZero c)
    (hOdd : ¬ Allowed n twisted) :
    ∃ B : Fin n → Fin n → A, (∀ i, B i i = 0) ∧ (∀ i j, B i j = -B j i) ∧
      ∀ u v w, ({u, v, w} : Finset (Vertex n)).card = 3 →
        ({u, v, w} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn →
        c.eval u v w = edgeCoboundary B u.1 v.1 w.1 := by
  obtain ⟨B, hdiag, hanti, haux⟩ := exists_column_primitive_on_auxEdge c hc hOdd
  let c' := subCoboundary c (fun u v => B u.1 v.1) (fun u => hdiag u.1)
    (fun u v => hanti u.1 v.1)
  exact ⟨B, hdiag, hanti, fun _ _ _ hcard hface =>
    sub_eq_zero.mp (eval_zero_of_neighborhood_completion c' haux hcard hface)⟩

end BipartiteLadder.FourDeletionCocycle
