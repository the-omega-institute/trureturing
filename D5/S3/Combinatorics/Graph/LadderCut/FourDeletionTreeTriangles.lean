/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The spanning-tree triangle subcomplex of a four-deletion ladder complex. -/

import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionFaces
import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionCokernel
import D5.S3.Geometry.FiniteRelativeSimplicialCollapse
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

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

open D5.S3.Geometry.FiniteElementaryCollapse (CollapsePair)
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Sequence)

omit [NeZero n] in
/-- Tree diameter of a face. On an edge this is the distance between its endpoints. -/
noncomputable def fourDeletionTreeDiameter (T : SimpleGraph (Vertex n))
    (s : Finset (Vertex n)) : ℕ :=
  s.sup fun u => s.sup (T.dist u)

omit [NeZero n] in
private theorem treeDiameter_pair (T : SimpleGraph (Vertex n)) (u v : Vertex n) :
    fourDeletionTreeDiameter T {u, v} = T.dist u v := by
  simp [fourDeletionTreeDiameter, Finset.sup_insert, SimpleGraph.dist_self,
    SimpleGraph.dist_comm (u := v) (v := u)]

omit [NeZero n] in
private theorem pair_subset_triangle {e : Finset (Vertex n)} {u v w : Vertex n}
    (hc : e.card = 2) (he : e ⊆ {u, v, w}) :
    e = {u, v} ∨ e = {u, w} ∨ e = {v, w} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  have ha := he (show a ∈ ({a, b} : Finset (Vertex n)) by simp)
  have hb := he (show b ∈ ({a, b} : Finset (Vertex n)) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first | exact (hab rfl).elim | simp [Finset.pair_comm]

omit [NeZero n] in
private theorem triangle_edge_eq_or_shorter (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    {u v w : Vertex n} (huv : fourDeletionVertexRank u < fourDeletionVertexRank v)
    (hn : ¬ T.Adj u v) (hw : fourDeletionTreeStep T u v w)
    {e : Finset (Vertex n)} (hc : e.card = 2) (he : e ⊆ {u, v, w}) :
    e = {u, v} ∨ fourDeletionTreeDiameter T e < T.dist u v := by
  rcases pair_subset_triangle hc he with rfl | rfl | rfl
  · exact Or.inl rfl
  · rw [treeDiameter_pair, SimpleGraph.dist_eq_one_iff_adj.mpr hw.1]
    exact Or.inr (hT.connected.one_lt_dist_of_ne_of_not_adj
      (fun h => (Nat.ne_of_lt huv) (congrArg fourDeletionVertexRank h)) hn)
  · rw [treeDiameter_pair, SimpleGraph.dist_comm (G := T) (u := v) (v := w), ← hw.2]
    exact Or.inr (Nat.lt_succ_self _)

omit [NeZero n] in
private theorem triangle_eq_of_index_eq (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    {u v w a b c : Vertex n} (huv : fourDeletionVertexRank u < fourDeletionVertexRank v)
    (hab : fourDeletionVertexRank a < fourDeletionVertexRank b)
    (hw : fourDeletionTreeStep T u v w) (hc : fourDeletionTreeStep T a b c)
    (he : ({u, v} : Finset (Vertex n)) = {a, b}) :
    ({u, v, w} : Finset (Vertex n)) = {a, b, c} := by
  have hne : u ≠ v := fun h => (Nat.ne_of_lt huv) (congrArg fourDeletionVertexRank h)
  have h₁ : u = a ∨ u = b := by
    have : u ∈ ({a, b} : Finset (Vertex n)) := he ▸ (by simp : u ∈ ({u, v} : Finset (Vertex n)))
    simpa using this
  have h₂ : v = a ∨ v = b := by
    have : v ∈ ({a, b} : Finset (Vertex n)) := he ▸ (by simp : v ∈ ({u, v} : Finset (Vertex n)))
    simpa using this
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact (hne rfl).elim
  · rw [ExistsUnique.unique (existsUnique_treeStep T hT hne) hw hc]
  · omega
  · exact (hne rfl).elim

/-- The spanning tree as a simplicial complex, with every vertex and every tree edge. -/
def fourDeletionSpanningTreeComplex (T : SimpleGraph (Vertex n)) :
    PreAbstractSimplicialComplex (Vertex n) where
  faces := {s | s.Nonempty ∧ s.card ≤ 2 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → T.Adj u v}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hcard, hadj⟩
    exact ⟨hs, fun t hsub ht =>
      ⟨ht, (Finset.card_le_card hsub).trans hcard,
        fun u hu v hv huv => hadj u (hsub hu) v (hsub hv) huv⟩⟩

private def treeTriangleStage (T : SimpleGraph (Vertex n))
    (remaining : Finset (Finset (Vertex n))) : PreAbstractSimplicialComplex (Vertex n) where
  faces := {s | s ∈ fourDeletionTreeTriangleComplex T ∧
    ∀ e ⊆ s, e.card = 2 → 1 < fourDeletionTreeDiameter T e → e ∈ remaining}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hremaining⟩
    obtain ⟨hne, hdown⟩ := (fourDeletionTreeTriangleComplex T).isRelLowerSet_faces hs
    exact ⟨hne, fun t hsub ht =>
      ⟨hdown hsub ht, fun e he => hremaining e (he.trans hsub)⟩⟩

omit [NeZero n] in
private theorem treeTriangleStage_empty (T : SimpleGraph (Vertex n)) (hT : T.IsTree) :
    treeTriangleStage T ∅ = fourDeletionSpanningTreeComplex T := by
  apply SetLike.ext
  intro s
  constructor
  · rintro ⟨⟨hne, hcard | ⟨u, v, w, huv, hn, _, rfl⟩⟩, hremaining⟩
    · refine ⟨hne, hcard, fun u hu v hv huv => ?_⟩
      by_contra hn
      have hdist := hT.connected.one_lt_dist_of_ne_of_not_adj huv hn
      have : ({u, v} : Finset (Vertex n)) ∈ (∅ : Finset (Finset (Vertex n))) :=
        hremaining _ (by simp [Finset.insert_subset_iff, hu, hv])
          (by simp [huv]) (by rwa [treeDiameter_pair])
      simp at this
    · have hne' : u ≠ v := fun h => (Nat.ne_of_lt huv) (congrArg fourDeletionVertexRank h)
      have hdist := hT.connected.one_lt_dist_of_ne_of_not_adj hne' hn
      have : ({u, v} : Finset (Vertex n)) ∈ (∅ : Finset (Finset (Vertex n))) :=
        hremaining _ (by simp) (by simp [hne']) (by rwa [treeDiameter_pair])
      simp at this
  · rintro ⟨hne, hcard, hadj⟩
    refine ⟨⟨hne, Or.inl hcard⟩, fun e he hc hd => ?_⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc
    have h := SimpleGraph.dist_eq_one_iff_adj.mpr (hadj u (he (by simp)) v (he (by simp)) huv)
    rw [treeDiameter_pair, h] at hd
    omega

omit [NeZero n] in
private theorem exists_ordered_edge {e : Finset (Vertex n)} (hc : e.card = 2) :
    ∃ u v : Vertex n, fourDeletionVertexRank u < fourDeletionVertexRank v ∧ e = {u, v} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  have hne : fourDeletionVertexRank a ≠ fourDeletionVertexRank b :=
    fun h => hab (fourDeletionVertexRank_injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, Finset.pair_comm _ _⟩

open scoped Sym2 in
omit [NeZero n] in
/-- The ordered first-step triangles are in bijection with the edges outside the tree.
Each triangle's indexing edge is its unique longest edge in the tree metric. -/
theorem fourDeletionTreeTriangle_card [LinearOrder (Vertex n)]
    (T : SimpleGraph (Vertex n)) (hT : T.IsTree) :
    Fintype.card (D5.S3.Geometry.FiniteSimplicialSingularHomology.Face
      (fourDeletionTreeTriangleComplex T) 2) = (2 * n - 1).choose 2 := by
  classical
  let E := (⊤ : SimpleGraph (Vertex n)) \ T
  let F := D5.S3.Geometry.FiniteSimplicialSingularHomology.Face
    (fourDeletionTreeTriangleComplex T) 2
  have index (f : F) : ∃ e : E.edgeSet, ∃ u v w,
      fourDeletionVertexRank u < fourDeletionVertexRank v ∧ ¬ T.Adj u v ∧
        fourDeletionTreeStep T u v w ∧ f.val = {u, v, w} ∧ e.val = s(u, v) := by
    have hf : f.val.Nonempty ∧ (f.val.card ≤ 2 ∨ fourDeletionTreeTriangle T f.val) :=
      f.property.1
    obtain ⟨u, v, w, huv, hn, hw, he⟩ :=
      hf.2.resolve_left (by rw [f.property.2]; decide)
    have hne : u ≠ v := fun h => huv.ne (congrArg fourDeletionVertexRank h)
    refine ⟨⟨s(u, v), ?_⟩, u, v, w, huv, hn, hw, he, rfl⟩
    change u ≠ v ∧ ¬ T.Adj u v
    exact ⟨hne, hn⟩
  choose edge u v w huv hn hw hf he using index
  have hpair (f : F) : (edge f).val.toFinset = {u f, v f} := by
    rw [he f, Sym2.toFinset_mk_eq]
  have hinj : Function.Injective edge := by
    intro f g h
    apply Subtype.ext
    rw [hf f, hf g]
    apply triangle_eq_of_index_eq T hT (huv f) (huv g) (hw f) (hw g)
    rw [← hpair f, ← hpair g, h]
  have hsurj : Function.Surjective edge := by
    rintro ⟨e, hem⟩
    have hc := E.card_toFinset_mem_edgeFinset
      ⟨e, SimpleGraph.mem_edgeFinset.mpr hem⟩
    obtain ⟨a, b, hab, habp⟩ := exists_ordered_edge hc
    have heq : e = s(a, b) := by
      apply Sym2.ext
      intro x
      rw [← Sym2.mem_toFinset, habp, ← Sym2.toFinset_mk_eq, Sym2.mem_toFinset]
    have hnadj : ¬ T.Adj a b := by
      rw [heq] at hem
      exact (show a ≠ b ∧ ¬ T.Adj a b from hem).2
    have hne : a ≠ b := fun h => hab.ne (congrArg fourDeletionVertexRank h)
    obtain ⟨c, hstep, _⟩ := existsUnique_treeStep T hT hne
    let f : F := ⟨{a, b, c}, ⟨by simp, Or.inr ⟨a, b, c, hab, hnadj, hstep, rfl⟩⟩,
      treeStep_card T hab hnadj hstep⟩
    have hchosen : ({u f, v f} : Finset (Vertex n)) ⊆ {a, b, c} := by
      change _ ⊆ f.val
      rw [hf f]
      simp
    have hp : ({a, b} : Finset (Vertex n)) ⊆ {u f, v f, w f} := by
      rw [← hf f]
      change ({a, b} : Finset (Vertex n)) ⊆ {a, b, c}
      simp
    have hcard : ({u f, v f} : Finset (Vertex n)).card = 2 := by
      have hh : u f ≠ v f := fun h => (huv f).ne (congrArg fourDeletionVertexRank h)
      simp [hh]
    have hsame : ({u f, v f} : Finset (Vertex n)) = {a, b} := by
      rcases triangle_edge_eq_or_shorter T hT hab hnadj hstep hcard hchosen with h | h
      · exact h
      rcases triangle_edge_eq_or_shorter T hT (huv f) (hn f) (hw f)
        (by simp [hne]) hp with h' | h'
      · exact h'.symm
      · rw [treeDiameter_pair] at h h'
        omega
    refine ⟨f, Subtype.ext ?_⟩
    apply Sym2.ext
    intro x
    rw [← Sym2.mem_toFinset, hpair f, hsame, ← habp, Sym2.mem_toFinset]
  rw [Fintype.card_congr (Equiv.ofBijective edge ⟨hinj, hsurj⟩), SimpleGraph.card_edgeSet]
  change ((⊤ : SimpleGraph (Vertex n)) \ T).edgeFinset.card = _
  rw [SimpleGraph.edgeFinset_sdiff, Finset.card_sdiff_of_subset
    (SimpleGraph.edgeFinset_mono le_top), SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    show T.edgeFinset.card = Fintype.card (Vertex n) - 1 from by
      have := hT.card_edgeFinset
      omega]
  have hv : Fintype.card (Vertex n) = 2 * n := by
    simp [Vertex, Nat.mul_comm]
  rw [hv]
  have hnpos : 2 * n = (2 * n - 1) + 1 := by
    have := hT.connected.nonempty
    obtain ⟨x⟩ := this
    have := x.1.isLt
    omega
  conv_lhs => arg 1; rw [hnpos, Nat.choose_succ_succ']
  simp

private abbrev treeTriangleFreePair (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (remaining : Finset (Finset (Vertex n)))
    (hshort : ∀ e ∈ remaining, ∀ f : Finset (Vertex n), f.card = 2 →
      1 < fourDeletionTreeDiameter T f → fourDeletionTreeDiameter T f <
        fourDeletionTreeDiameter T e → f ∈ remaining)
    {u v w : Vertex n} (huv : fourDeletionVertexRank u < fourDeletionVertexRank v)
    (he : {u, v} ∈ remaining) (hd : 1 < fourDeletionTreeDiameter T {u, v})
    (hmax : ∀ f ∈ remaining, fourDeletionTreeDiameter T f ≤ fourDeletionTreeDiameter T {u, v})
    (hw : fourDeletionTreeStep T u v w) : CollapsePair (Vertex n) := by
  have hne : u ≠ v := fun h => (Nat.ne_of_lt huv) (congrArg fourDeletionVertexRank h)
  have hn : ¬ T.Adj u v := by
    intro h
    rw [treeDiameter_pair, SimpleGraph.dist_eq_one_iff_adj.mpr h] at hd
    omega
  have hc : ({u, v} : Finset (Vertex n)).card = 2 := by simp [hne]
  have hapex : w ∉ ({u, v} : Finset (Vertex n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hw.1.ne.symm, fun h => hn (h ▸ hw.1)⟩
  have hupper : insert w ({u, v} : Finset (Vertex n)) = {u, v, w} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine {
    ambient := treeTriangleStage T remaining
    lower := {u, v}
    apex := w
    lower_nonempty := by simp
    apex_notMem := hapex
    upper_mem := ?_
    free := ?_ }
  · rw [hupper]
    refine ⟨⟨by simp, Or.inr ⟨u, v, w, huv, hn, hw, rfl⟩⟩, fun f hf hfcard hfdist => ?_⟩
    rcases triangle_edge_eq_or_shorter T hT huv hn hw hfcard hf with rfl | hlt
    · exact he
    · rw [← treeDiameter_pair T u v] at hlt
      exact hshort _ he f hfcard hfdist hlt
  · intro s hs hsub
    obtain ⟨⟨_, hcard | ⟨a, b, c, hab, hnab, hstep, rfl⟩⟩, hremaining⟩ := hs
    · have := Finset.card_lt_card hsub
      omega
    · rcases triangle_edge_eq_or_shorter T hT hab hnab hstep hc hsub.subset with heq | hlt
      · exact (triangle_eq_of_index_eq T hT huv hab hw hstep heq).symm.trans hupper.symm
      · have habne : a ≠ b := fun h => (Nat.ne_of_lt hab) (congrArg fourDeletionVertexRank h)
        have hdist := hT.connected.one_lt_dist_of_ne_of_not_adj habne hnab
        have hmem := hremaining {a, b} (by simp) (by simp [habne])
          ((treeDiameter_pair T a b).symm ▸ hdist)
        have hle := hmax _ hmem
        rw [treeDiameter_pair T a b, treeDiameter_pair T u v] at hle
        rw [treeDiameter_pair T u v] at hlt
        exact (not_lt_of_ge hle hlt).elim

omit [NeZero n] in
private theorem treeTriangleStage_erase (T : SimpleGraph (Vertex n))
    (remaining : Finset (Finset (Vertex n))) (P : CollapsePair (Vertex n))
    (ha : P.ambient = treeTriangleStage T remaining)
    (hc : P.lower.card = 2) (hd : 1 < fourDeletionTreeDiameter T P.lower) :
    P.retained = treeTriangleStage T (remaining.erase P.lower) := by
  apply SetLike.ext
  intro s
  change (s ∈ P.ambient ∧ ¬ P.lower ⊆ s) ↔ _
  rw [ha]
  constructor
  · rintro ⟨⟨hs, hremain⟩, hlower⟩
    refine ⟨hs, fun f hf hfc hfd => Finset.mem_erase.mpr ⟨?_, hremain f hf hfc hfd⟩⟩
    rintro rfl
    exact hlower hf
  · rintro ⟨hs, hremain⟩
    exact ⟨⟨hs, fun f hf hfc hfd => Finset.mem_of_mem_erase (hremain f hf hfc hfd)⟩,
      fun h => (Finset.mem_erase.mp (hremain P.lower h hc hd)).1 rfl⟩

omit [NeZero n] in
private theorem exists_treeTriangleSequence (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (remaining : Finset (Finset (Vertex n)))
    (hlong : ∀ e ∈ remaining, e.card = 2 ∧ 1 < fourDeletionTreeDiameter T e)
    (hshort : ∀ e ∈ remaining, ∀ f : Finset (Vertex n), f.card = 2 →
      1 < fourDeletionTreeDiameter T f → fourDeletionTreeDiameter T f <
        fourDeletionTreeDiameter T e → f ∈ remaining) :
    ∃ S : Sequence (treeTriangleStage T remaining) (fourDeletionSpanningTreeComplex T),
      S.pairs.Pairwise (fun P Q =>
        fourDeletionTreeDiameter T Q.lower ≤ fourDeletionTreeDiameter T P.lower) ∧
      ∀ e, e ∈ remaining ↔ ∃ P ∈ S.pairs, P.lower = e := by
  revert hlong hshort
  refine Finset.strongInductionOn remaining ?_
  intro remaining ih hlong hshort
  rcases remaining.eq_empty_or_nonempty with rfl | hne
  · refine ⟨(Sequence.refl _).cast rfl (treeTriangleStage_empty T hT), ?_⟩
    simp [Sequence.pairs_cast, Sequence.pairs]
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image remaining (fourDeletionTreeDiameter T) hne
  obtain ⟨hc, hd⟩ := hlong e he
  obtain ⟨u, v, huv, rfl⟩ := exists_ordered_edge hc
  have huvne : u ≠ v := fun h => (Nat.ne_of_lt huv) (congrArg fourDeletionVertexRank h)
  obtain ⟨w, hw, _⟩ := existsUnique_treeStep T hT huvne
  let P := treeTriangleFreePair T hT remaining hshort huv he hd hmax hw
  have hret : P.retained = treeTriangleStage T (remaining.erase {u, v}) :=
    treeTriangleStage_erase T remaining P rfl hc hd
  obtain ⟨tail, horder, hused⟩ := ih _ (Finset.erase_ssubset he)
    (fun f hf => hlong f (Finset.mem_of_mem_erase hf)) (by
      intro f hf g hgc hgd hlt
      have hf' := Finset.mem_of_mem_erase hf
      exact Finset.mem_erase.mpr ⟨fun h => by subst g; exact (not_lt_of_ge (hmax f hf')) hlt,
        hshort f hf' g hgc hgd hlt⟩)
  refine ⟨Sequence.step P (tail.cast hret.symm rfl), ?_⟩
  simp only [Sequence.pairs, Sequence.pairs_cast, List.pairwise_cons, List.mem_cons]
  refine ⟨⟨?_, horder⟩, ?_⟩
  · intro Q hQ
    have hQ' := (hused Q.lower).mpr ⟨Q, hQ, rfl⟩
    exact hmax _ (Finset.mem_of_mem_erase hQ')
  · intro f
    constructor
    · intro hf
      by_cases h : f = P.lower
      · exact ⟨P, Or.inl rfl, h.symm⟩
      · obtain ⟨Q, hQ, hQf⟩ := (hused f).mp (Finset.mem_erase.mpr ⟨h, hf⟩)
        exact ⟨Q, Or.inr hQ, hQf⟩
    · rintro ⟨Q, rfl | hQ, rfl⟩
      · exact he
      · exact Finset.mem_of_mem_erase ((hused Q.lower).mpr ⟨Q, hQ, rfl⟩)

private noncomputable def nonTreeEdges (T : SimpleGraph (Vertex n)) :
    Finset (Finset (Vertex n)) :=
  Finset.univ.filter fun e => e.card = 2 ∧ 1 < fourDeletionTreeDiameter T e

omit [NeZero n] in
private theorem treeTriangleStage_full (T : SimpleGraph (Vertex n)) :
    treeTriangleStage T (nonTreeEdges T) = fourDeletionTreeTriangleComplex T := by
  apply SetLike.ext
  intro s
  exact ⟨fun hs => hs.1, fun hs => ⟨hs, fun e _ hc hd => by simp [nonTreeEdges, hc, hd]⟩⟩

/-- Collapse the tree-triangle complex onto the spanning tree. Each non-tree
edge is removed with its own triangle, in nonincreasing tree distance. -/
noncomputable def fourDeletionTreeTriangleCollapse (T : SimpleGraph (Vertex n)) (hT : T.IsTree) :
    {S : Sequence (fourDeletionTreeTriangleComplex T) (fourDeletionSpanningTreeComplex T) //
      S.pairs.Pairwise (fun P Q =>
        fourDeletionTreeDiameter T Q.lower ≤ fourDeletionTreeDiameter T P.lower) ∧
      ∀ e : Finset (Vertex n), (e.card = 2 ∧ 1 < fourDeletionTreeDiameter T e) ↔
        ∃ P ∈ S.pairs, P.lower = e} := by
  have h := exists_treeTriangleSequence T hT (nonTreeEdges T)
    (fun e he => by simpa [nonTreeEdges] using he)
    (fun _ _ f hc hd _ => by simp [nonTreeEdges, hc, hd])
  refine ⟨h.choose.cast (treeTriangleStage_full T) rfl, ?_⟩
  rw [Sequence.pairs_cast]
  simpa only [nonTreeEdges, Finset.mem_filter_univ] using h.choose_spec

end BipartiteLadder

noncomputable section

open D5.S3.Geometry.FiniteSimplicialSingularHomology

namespace BipartiteLadder.FourDeletionCokernel

variable {V : Type} [Fintype V] [LinearOrder V]
variable (K : PreAbstractSimplicialComplex V)

open CategoryTheory Limits
open D5.S3.Geometry.FiniteElementaryCollapse (CollapsePair)
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Sequence)

/-- The unit vector of an ordered face in the ambient chain group. -/
def faceGenerator {p : ℕ} (s : Face K p) : orderedGroup K p :=
  (faceι K s).hom 1

/-- The subgroup generated by ambient ordered faces that belong to a subcomplex. -/
def faceSpan (J : PreAbstractSimplicialComplex V) (p : ℕ) :
    Submodule ℤ (orderedGroup K p) :=
  Submodule.span ℤ {x | ∃ s : Face K p, s.val ∈ J ∧ x = faceGenerator K s}

omit [Fintype V] [LinearOrder V] in
private theorem generator_mem_faceSpan {J : PreAbstractSimplicialComplex V}
    {p : ℕ} (s : Face K p) (hs : s.val ∈ J) : faceGenerator K s ∈ faceSpan K J p :=
  Submodule.subset_span ⟨s, hs, rfl⟩

/-- The boundary of an increasing face has a sign for each vertex given by its rank in the face. -/
omit [Fintype V] in
theorem boundary_generator {p : ℕ} (s : Face K (p + 1)) :
    (orderedBoundary K p).hom (faceGenerator K s) =
      ∑ v : s.val, ((-1 : ℤ) ^ (s.val.filter (fun w => w < v.val)).card) •
        faceGenerator K (eraseFace K s v) := by
  classical
  change ((faceι K s ≫ orderedBoundary K p).hom) 1 = _
  simp [orderedBoundary, faceι, faceGenerator, LinearMap.sum_apply]

private theorem edgeGenerator_mem_of_collapse
    {J L B : PreAbstractSimplicialComplex V}
    (deq : DecidableEq V) (S : @Sequence V _ deq J L) (hJB : J ≤ B) (hBK : B ≤ K)
    (hc : ∀ P ∈ S.pairs, P.lower.card = 2)
    (e : Face K 1) (he : e.val ∈ J) :
    faceGenerator K e ∈ (faceSpan K B 2).map (d₂ K) ⊔ faceSpan K L 1 := by
  classical
  induction S generalizing e with
  | refl J =>
    exact Submodule.mem_sup_right (generator_mem_faceSpan K e he)
  | @step P L tail ih =>
    have hret := P.retained_le.trans hJB
    have htail : ∀ Q ∈ tail.pairs, Q.lower.card = 2 :=
      fun Q hQ => hc Q (List.mem_cons_of_mem _ hQ)
    by_cases hsub : P.lower ⊆ e.val
    · have hcard := hc P (List.mem_cons_self)
      have hel : P.lower = e.val :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard, e.property.2])
      have hcardUpper : P.upper.card = 3 := by
        rw [Finset.card_insert_of_notMem P.apex_notMem, hcard]
      let t : Face K 2 := ⟨P.upper, hBK (hJB P.upper_mem), hcardUpper⟩
      let a : t.val := ⟨P.apex, Finset.mem_insert_self _ _⟩
      let term (v : t.val) : orderedGroup K 1 :=
        ((-1 : ℤ) ^ (t.val.filter (fun w => w < v.val)).card) •
          faceGenerator K (eraseFace K t v)
      let M := (faceSpan K B 2).map (d₂ K) ⊔ faceSpan K L 1
      have htotal : (∑ v : t.val, term v) ∈ M := by
        change (∑ v : t.val, _ • faceGenerator K (eraseFace K t v)) ∈ M
        rw [← boundary_generator]
        exact Submodule.mem_sup_left ⟨faceGenerator K t,
          generator_mem_faceSpan K t (hJB P.upper_mem), rfl⟩
      have hrest : (∑ v ∈ Finset.univ.erase a, term v) ∈ M := by
        apply Submodule.sum_mem
        intro v hv
        have hne : v.val ≠ P.apex := fun h =>
          (Finset.mem_erase.mp hv).1 (Subtype.ext h)
        have hvlow := (Finset.mem_insert.mp v.property).resolve_left hne
        change _ • faceGenerator K (eraseFace K t v) ∈ M
        apply zsmul_mem
        apply ih hret htail (eraseFace K t v)
        exact ⟨(P.ambient.isRelLowerSet_faces P.upper_mem).2
          (@Finset.erase_subset V LinearOrder.toDecidableEq _ _) (Finset.card_pos.mp (by
            rw [(eraseFace K t v).property.2]
            decide)),
          fun h => (@Finset.notMem_erase V LinearOrder.toDecidableEq _ _) (h hvlow)⟩
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at htotal
      have ha : term a ∈ M := by
        simpa only [add_sub_cancel_left] using M.sub_mem htotal hrest
      have hae : eraseFace K t a = e := by
        apply Subtype.ext
        rw [← hel]
        ext x
        change x ∈ @Finset.erase V LinearOrder.toDecidableEq P.upper P.apex ↔ _
        simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hne, hx⟩ => hx.resolve_left hne,
          fun hx => ⟨fun h => P.apex_notMem (h ▸ hx), Or.inr hx⟩⟩
      change ((-1 : ℤ) ^ (t.val.filter (fun w => w < a.val)).card) •
        faceGenerator K (eraseFace K t a) ∈ M at ha
      rw [hae] at ha
      let k := (t.val.filter (fun w => w < a.val)).card
      change ((-1 : ℤ) ^ k) • faceGenerator K e ∈ M at ha
      rcases neg_one_pow_eq_or ℤ k with hs | hs
      · simpa [hs] using ha
      · simpa [hs] using ha
    · exact ih hret htail e ⟨he, hsub⟩

variable {n : ℕ} [NeZero n]

/-- Each ordered edge generator of the cut complex reduces modulo boundaries
of tree triangles to a chain on the spanning tree. -/
theorem fourDeletionEdgeReduction (twisted : Bool) (hn : 5 ≤ n)
    [LinearOrder (Vertex n)] (T : SimpleGraph (Vertex n))
    (hT : T.IsTree) (hsub : T ≤ fourDeletionAuxGraph twisted hn) :
    ∀ e : Face (fourDeletionCutComplex twisted hn) 1,
      faceGenerator (fourDeletionCutComplex twisted hn) e ∈
        (faceSpan (fourDeletionCutComplex twisted hn) (fourDeletionTreeTriangleComplex T) 2).map
          (d₂ (fourDeletionCutComplex twisted hn)) ⊔
        faceSpan (fourDeletionCutComplex twisted hn) (fourDeletionSpanningTreeComplex T) 1 := by
  intro e
  let collapse := fourDeletionTreeTriangleCollapse T hT
  apply edgeGenerator_mem_of_collapse _ (inferInstanceAs (DecidableEq (Fin n × Bool)))
    collapse.val le_rfl
    (fourDeletionTreeTriangleComplex_le twisted hn T hsub)
  · intro P hP
    exact ((collapse.property.2 P.lower).mpr ⟨P, hP, rfl⟩).1
  · exact ⟨(fourDeletionCutComplex twisted hn).isRelLowerSet_faces e.property.1 |>.1,
      Or.inl (by rw [e.property.2])⟩

/-- Extend vertex weights linearly to ordered zero-chains. -/
private def vertexWeight (f : V → ℤ) : orderedGroup K 0 →ₗ[ℤ] ℤ :=
  (Sigma.desc fun s : Face K 0 =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℤ (∑ v ∈ s.val, f v))).hom

omit [Fintype V] [LinearOrder V] in
private theorem vertexWeight_generator (f : V → ℤ) (s : Face K 0) :
    vertexWeight K f (faceGenerator K s) = ∑ v ∈ s.val, f v := by
  change ((faceι K s ≫ _) : Z ⟶ Z).hom 1 = _
  simp [faceι]

omit [Fintype V] in
private theorem vertexWeight_boundary (f : V → ℤ) (e : Face K 1)
    {u v : V} (huv : u < v) (he : e.val = {u, v}) :
    vertexWeight K f ((orderedBoundary K 0).hom (faceGenerator K e)) = f v - f u := by
  classical
  let a : e.val := ⟨u, by simp [he]⟩
  let b : e.val := ⟨v, by simp [he]⟩
  have hab : a ≠ b := fun h => huv.ne (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset e.val) = {a, b} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hx : (x : V) = u ∨ (x : V) = v := by simpa [he] using x.property
    exact hx.imp Subtype.ext Subtype.ext
  have ha : (eraseFace K e a).val = {v} := by
    change e.val.erase u = _
    rw [he]
    simp [huv.ne]
  have hb : (eraseFace K e b).val = {u} := by
    change e.val.erase v = _
    rw [he, Finset.pair_comm]
    simp [huv.ne']
  rw [boundary_generator, map_sum, huniv, Finset.sum_pair hab]
  simp [a, b, vertexWeight_generator, ha, hb, he, Finset.filter_insert,
    Finset.filter_singleton, huv, not_lt_of_ge huv.le, sub_eq_add_neg]

omit [Fintype V] in
private theorem exists_increasing_endpoints (e : Face K 1) :
    ∃ u v, u < v ∧ e.val = {u, v} := by
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp e.property.2
  rcases lt_or_gt_of_ne huv with h | h
  · exact ⟨u, v, h, he⟩
  · exact ⟨v, u, h, he.trans (Finset.pair_comm _ _)⟩

open scoped Sym2

omit [Fintype V] in
/-- Each coefficient of a tree chain is recovered by summing its boundary
over the component of the lower endpoint after deleting that edge. -/
private theorem forestChain_eq_zero [Finite V] (T : SimpleGraph V) (hT : T.IsAcyclic)
    (J : PreAbstractSimplicialComplex V)
    (hJ : ∀ s ∈ J, ∀ {a b}, a ∈ s → b ∈ s → a ≠ b → T.Adj a b)
    {x : orderedGroup K 1} (hx : x ∈ faceSpan K J 1)
    (hzero : (orderedBoundary K 0).hom x = 0) : x = 0 := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let E := {e : Face K 1 // e.val ∈ J}
  let g : E → orderedGroup K 1 := fun e => faceGenerator K e.val
  have hspan : faceSpan K J 1 = Submodule.span ℤ (Set.range g) := by
    unfold faceSpan
    congr 1
    ext y
    exact ⟨fun ⟨s, hs, h⟩ => ⟨⟨s, hs⟩, h.symm⟩,
      fun ⟨s, h⟩ => ⟨s.val, s.property, h.symm⟩⟩
  rw [hspan] at hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  suffices hc : ∀ e, c e = 0 by
    change Fintype.linearCombination ℤ g c = 0
    rw [show c = 0 from funext hc, map_zero]
  intro e
  obtain ⟨u, v, huv, he⟩ := exists_increasing_endpoints K e.val
  have hadj : T.Adj u v := hJ _ e.property (by simp [he]) (by simp [he]) huv.ne
  let G := T.deleteEdges {s(u, v)}
  let f (w : V) : ℤ := if G.Reachable u w then 1 else 0
  have hfu : f u = 1 := ite_eq_left SimpleGraph.Reachable.rfl
  have hfv : f v = 0 :=
    ite_eq_right (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT hadj)
  have hread : vertexWeight K f
      ((orderedBoundary K 0).hom (g e)) = -1 := by
    rw [vertexWeight_boundary K f e.val huv he, hfu, hfv]
    decide
  have hother (j : E) (hne : j ≠ e) :
      vertexWeight K f ((orderedBoundary K 0).hom (g j)) = 0 := by
    obtain ⟨a, b, hab, hj⟩ := exists_increasing_endpoints K j.val
    have hne' : s(a, b) ≠ s(u, v) := by
      intro h
      apply hne
      apply Subtype.ext
      apply Subtype.ext
      rw [hj, he]
      simpa only [Sym2.toFinset_mk_eq] using congrArg Sym2.toFinset h
    have hjadj : G.Adj a b := SimpleGraph.deleteEdges_adj.mpr
      ⟨hJ _ j.property (by simp [hj]) (by simp [hj]) hab.ne, by simpa using hne'⟩
    have hf : f a = f b := by
      have hr : G.Reachable u a ↔ G.Reachable u b :=
        ⟨fun h => h.trans hjadj.reachable, fun h => h.trans hjadj.symm.reachable⟩
      simp only [f]
      rw [hr]
    rw [vertexWeight_boundary K f j.val hab hj, hf, sub_self]
  have hs := congrArg (vertexWeight K f) hzero
  simp only [map_sum, LinearMap.map_smul, map_zero] at hs
  rw [Finset.sum_eq_single e (fun j _ hne => by rw [hother j hne, smul_zero])
    (fun h => (h (Finset.mem_univ e)).elim), hread, smul_eq_mul, mul_neg_one,
    neg_eq_zero] at hs
  exact hs

omit [Fintype V] [LinearOrder V] in
private theorem mem_of_all_face_generators {p : ℕ} (M : Submodule ℤ (orderedGroup K p))
    (hM : ∀ s : Face K p, faceGenerator K s ∈ M) (x : orderedGroup K p) : x ∈ M := by
  let : Module ℤ (orderedGroup K p ⧸ M) := Submodule.Quotient.module M
  let Q := ModuleCat.of ℤ (orderedGroup K p ⧸ M)
  have hq : (ModuleCat.ofHom M.mkQ : orderedGroup K p ⟶ Q) = 0 := by
    apply Sigma.hom_ext
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change M.mkQ (faceGenerator K s) = 0
    exact (Submodule.Quotient.mk_eq_zero M).mpr (hM s)
  exact (Submodule.Quotient.mk_eq_zero M).mp
    (congrArg (fun f : orderedGroup K p ⟶ Q => f.hom x) hq)

/-- Every ordered triangle chain in the cut complex has the same boundary
as a chain in the span of the triangles of the tree collapse. -/
theorem fourDeletionFilling (twisted : Bool) (hn : 5 ≤ n)
    [LinearOrder (Vertex n)] (T : SimpleGraph (Vertex n))
    (hT : T.IsTree) (hsub : T ≤ fourDeletionAuxGraph twisted hn)
    (c : orderedGroup (fourDeletionCutComplex twisted hn) 2) :
    ∃ b ∈ faceSpan (fourDeletionCutComplex twisted hn) (fourDeletionTreeTriangleComplex T) 2,
      d₂ (fourDeletionCutComplex twisted hn) b = d₂ (fourDeletionCutComplex twisted hn) c := by
  let K := fourDeletionCutComplex twisted hn
  let B₂ := faceSpan K (fourDeletionTreeTriangleComplex T) 2
  let E := faceSpan K (fourDeletionSpanningTreeComplex T) 1
  have h : d₂ K c ∈ B₂.map (d₂ K) ⊔ E :=
    mem_of_all_face_generators K _ (fourDeletionEdgeReduction twisted hn T hT hsub) _
  obtain ⟨_, ⟨b, hb, rfl⟩, x, hx, hsum⟩ := Submodule.mem_sup.mp h
  have hdd (z : orderedGroup K 2) : (orderedBoundary K 0).hom (d₂ K z) = 0 :=
    congrArg (fun f : orderedGroup K 2 ⟶ orderedGroup K 0 => f.hom z)
      (orderedBoundary_squared K 0)
  have hzero := congrArg ((orderedBoundary K 0).hom) hsum
  simp only [map_add, hdd, zero_add] at hzero
  have hxzero : x = 0 :=
    forestChain_eq_zero K T hT.isAcyclic (fourDeletionSpanningTreeComplex T)
      (fun _ hmem {a b} ha hb hab => hmem.2.2 a ha b hb hab) hx hzero
  rw [hxzero, add_zero] at hsum
  exact ⟨b, hb, hsum⟩

end BipartiteLadder.FourDeletionCokernel
