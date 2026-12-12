/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The spanning-tree triangle subcomplex of a four-deletion ladder complex. -/

import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionFaces
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! The first step of the tree path from the smaller endpoint of each
non-tree edge specifies a triangle in the four-deletion cut complex. -/

set_option autoImplicit false

namespace BipartiteLadder

variable {n : ℕ} [NeZero n]

/-- Order physical vertices by column, with the false rail first. -/
def fourDeletionVertexRank (u : Vertex n) : ℕ :=
  2 * u.1.val + if u.2 then 1 else 0

omit [NeZero n] in
/-- The ranks distinguish the physical vertices. -/
theorem fourDeletionVertexRank_injective :
    Function.Injective (fourDeletionVertexRank : Vertex n → ℕ) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  cases b <;> cases c <;> simp only [fourDeletionVertexRank, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero] at h
  · exact congrArg (fun k : Fin n => (k, false)) (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg (fun k : Fin n => (k, true)) (Fin.ext (by omega))

/-- A first step along a shortest tree path from `u` to `v`. -/
def fourDeletionTreeStep (T : SimpleGraph (Vertex n)) (u v w : Vertex n) : Prop :=
  T.Adj u w ∧ T.dist w v + 1 = T.dist u v

omit [NeZero n] in
private theorem treeStep_card (T : SimpleGraph (Vertex n)) {u v w : Vertex n}
    (huv : fourDeletionVertexRank u < fourDeletionVertexRank v)
    (hnadj : ¬ T.Adj u v) (hw : fourDeletionTreeStep T u v w) :
    ({u, v, w} : Finset (Vertex n)).card = 3 := by
  refine Finset.card_eq_three.mpr ⟨u, v, w, ?_, hw.1.ne, ?_, rfl⟩
  · exact fun h => (Nat.ne_of_lt huv) (congrArg fourDeletionVertexRank h)
  · rintro rfl
    exact hnadj hw.1

omit [NeZero n] in
private theorem existsUnique_treeStep (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    {u v : Vertex n} (hne : u ≠ v) :
    ∃! w, fourDeletionTreeStep T u v w := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
  have firstStep : ∃ w, fourDeletionTreeStep T u v w := by
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ w _ he q =>
      refine ⟨w, he, ?_⟩
      have h₁ := T.dist_le q
      have h₂ : T.dist u v ≤ T.dist u w + T.dist w v := hT.connected.dist_triangle
      have h₃ := SimpleGraph.dist_eq_one_iff_adj.mpr he
      rw [SimpleGraph.Walk.length_cons] at hp
      omega
  obtain ⟨w, hw⟩ := firstStep
  refine ⟨w, hw, fun x hx => ?_⟩
  have pathOfStep {y : Vertex n} (hy : fourDeletionTreeStep T u v y) :
      ∃ p : T.Walk u v, p.IsPath ∧ p.snd = y := by
    obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist y v
    refine ⟨.cons hy.1 q, SimpleGraph.Walk.isPath_of_length_eq_dist _ ?_, by simp⟩
    rw [SimpleGraph.Walk.length_cons, hq, hy.2]
  obtain ⟨q, hq, hqw⟩ := pathOfStep hw
  obtain ⟨r, hr, hrx⟩ := pathOfStep hx
  have he := ExistsUnique.unique (hT.existsUnique_path u v) hr hq
  exact hrx.symm.trans ((congrArg (fun p : T.Walk u v => p.snd) he).trans hqw)

/-- A triangle indexed by an edge outside the tree and its first tree-path step. -/
def fourDeletionTreeTriangle (T : SimpleGraph (Vertex n)) (s : Finset (Vertex n)) : Prop :=
  ∃ u v w, fourDeletionVertexRank u < fourDeletionVertexRank v ∧ ¬ T.Adj u v ∧
    fourDeletionTreeStep T u v w ∧ s = {u, v, w}

/-- The full one-skeleton together with exactly the specified tree triangles. -/
def fourDeletionTreeTriangleComplex (T : SimpleGraph (Vertex n)) :
    PreAbstractSimplicialComplex (Vertex n) where
  faces := {s | s.Nonempty ∧ (s.card ≤ 2 ∨ fourDeletionTreeTriangle T s)}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hlow | ⟨u, v, w, huv, he, hw, rfl⟩⟩
    · exact ⟨hs, fun _ hsub ht => ⟨ht, Or.inl ((Finset.card_le_card hsub).trans hlow)⟩⟩
    · refine ⟨hs, fun t hsub ht => ⟨ht, ?_⟩⟩
      by_cases ht' : t.card ≤ 2
      · exact Or.inl ht'
      have hc := treeStep_card T huv he hw
      have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact Or.inr ⟨u, v, w, huv, he, hw, hEq⟩

private theorem pair_face (twisted : Bool) (hn : 5 ≤ n) (u v : Vertex n) (hne : u ≠ v) :
    ({u, v} : Finset (Vertex n)) ∈ fourDeletionCutComplex twisted hn := by
  let p : Vertex n := (u.1, !u.2)
  have hup : u ≠ p := by
    intro he
    have h := congrArg Prod.snd he
    change u.2 = !u.2 at h
    simp at h
  have haux : (fourDeletionAuxGraph twisted hn).Adj u p := Or.inl ⟨rfl, rfl⟩
  by_cases hvp : v = p
  · let w : Vertex n := (next u.1, false)
    have hwu : w ≠ u := fun h => next_ne (by omega : 2 ≤ n) u.1 (congrArg Prod.fst h)
    have hvcol := congrArg Prod.fst hvp
    have hwv : w ≠ v := fun h => next_ne (by omega : 2 ≤ n) u.1
      ((congrArg Prod.fst h).trans hvcol)
    have hc : ({u, v, w} : Finset (Vertex n)).card = 3 := Finset.card_eq_three.mpr
      ⟨u, v, w, hne, hwu.symm, hwv.symm, rfl⟩
    have hf := triangle_face_of_auxEdge twisted hn hc
      ⟨u, by simp, v, by simp, hvp ▸ haux⟩
    exact ((fourDeletionCutComplex twisted hn).isRelLowerSet_faces hf).2 (by simp) (by simp)
  · have hc : ({u, v, p} : Finset (Vertex n)).card = 3 := Finset.card_eq_three.mpr
      ⟨u, v, p, hne, hup, hvp, rfl⟩
    have hf := triangle_face_of_auxEdge twisted hn hc ⟨u, by simp, p, by simp, haux⟩
    exact ((fourDeletionCutComplex twisted hn).isRelLowerSet_faces hf).2 (by simp) (by simp)

/-- The spanning-tree triangle complex embeds in the four-deletion cut complex. -/
theorem fourDeletionTreeTriangleComplex_le (twisted : Bool) (hn : 5 ≤ n)
    (T : SimpleGraph (Vertex n)) (hT : T ≤ fourDeletionAuxGraph twisted hn) :
    fourDeletionTreeTriangleComplex T ≤ fourDeletionCutComplex twisted hn := by
  intro s hs
  obtain ⟨hs, hlow | ⟨u, v, w, huv, he, hw, rfl⟩⟩ :
      s.Nonempty ∧ (s.card ≤ 2 ∨ fourDeletionTreeTriangle T s) := hs
  · rcases (show s.card = 1 ∨ s.card = 2 by have := hs.card_pos; omega) with h | h
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h
      let v : Vertex n := (next u.1, false)
      have hne : u ≠ v := fun he =>
        next_ne (by omega : 2 ≤ n) u.1 (congrArg Prod.fst he).symm
      exact ((fourDeletionCutComplex twisted hn).isRelLowerSet_faces
        (pair_face twisted hn u v hne)).2 (by simp) (by simp)
    · obtain ⟨u, v, hne, rfl⟩ := Finset.card_eq_two.mp h
      exact pair_face twisted hn u v hne
  · exact triangle_face_of_auxEdge twisted hn (treeStep_card T huv he hw)
      ⟨u, by simp, w, by simp, hT hw.1⟩

/-- There is a spanning tree of the auxiliary graph whose associated
subcomplex contains the whole one-skeleton and the first-step triangle of
each non-tree edge. The step is unique and reduces the distance to the
other endpoint by one. -/
theorem exists_fourDeletionTreeTriangleComplex (twisted : Bool) (hn : 5 ≤ n) :
    ∃ T ≤ fourDeletionAuxGraph twisted hn, T.IsTree ∧
      fourDeletionTreeTriangleComplex T ≤ fourDeletionCutComplex twisted hn ∧
      ∀ u v, fourDeletionVertexRank u < fourDeletionVertexRank v → ¬ T.Adj u v →
        ∃! w, fourDeletionTreeStep T u v w := by
  obtain ⟨T, hle, hT⟩ := (fourDeletionAuxGraph_connected twisted hn).exists_isTree_le
  exact ⟨T, hle, hT, fourDeletionTreeTriangleComplex_le twisted hn T hle,
    fun _ _ huv _ => existsUnique_treeStep T hT
      (fun h => (Nat.ne_of_lt huv) (congrArg fourDeletionVertexRank h))⟩

end BipartiteLadder
