/- GID: D5/S3/Topology/StableCategory/AmbientMarkGate
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/AmbientMarkGate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ambient hitting faces contract the union map of a reduced mark nerve. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.MarkCofaceNerve

/-! Ambient intersection and dominated-mark deletion for cofacet nerves. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.AmbientMarkGate

open BarycentricGraphDistance (Face)
open Relation (EqvGen)

section HittingFaces

open ConnectedCategoryGraft (Categorical)
open MarkCofaceNerve (NerveFace aboveMarks unionMarks categorical_aboveMarks_iff_unionMarks_nullhomotopic)
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private fence_pi from D5.S3.Topology.StableCategory.ExceptionalEdgeCover

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- After a fence on the nerve, each comparable component only needs an
ambient face meeting every representative union. Intersecting with that
face contracts the union map, even for a component with a cycle. -/
theorem categorical_aboveMarks_of_hitting_faces {ι : Type*} [Finite ι]
    (E : Finset (Face K)) (q : NerveFace K E →o NerveFace K E)
    (hq : EqvGen (· ≤ ·) OrderHom.id q)
    (label : NerveFace K E → ι)
    (constantOnComparables : ∀ ⦃s t⦄, s ≤ t → label s = label t)
    (face : ι → Face K)
    (hit : ∀ s, ((unionMarks K E (q s)).val ∩ (face (label s)).val).Nonempty)
    (p : Face K) (connected : ∀ j, EqvGen (· ≤ ·) (face j) p) :
    Categorical (aboveMarks E) := by
  apply (categorical_aboveMarks_iff_unionMarks_nullhomotopic E).mpr
  let lift (f : NerveFace K E →o NerveFace K E) := (unionMarks K E).comp f
  have initial : EqvGen (· ≤ ·) (unionMarks K E) (lift q) := by
    change EqvGen (· ≤ ·) (lift OrderHom.id) (lift q)
    exact map_fence lift (fun f g h => .rel _ _ (fun s =>
      (unionMarks K E).monotone (OrderHom.le_def.mp h s))) hq
  let carry (f : ι → Face K) : NerveFace K E →o Face K :=
    ⟨fun s => f (label s), fun _ _ h => le_of_eq (congrArg f (constantOnComparables h))⟩
  let cut : NerveFace K E →o Face K :=
    ⟨fun s => ⟨(lift q s).val ∩ (face (label s)).val,
        (K.isRelLowerSet_faces (lift q s).property).2 Finset.inter_subset_left (hit s)⟩,
      fun s t h => Finset.inter_subset_inter ((lift q).monotone h)
        (le_of_eq (congrArg (fun j => (face j).val) (constantOnComparables h)))⟩
  have down : cut ≤ lift q := fun _ => Finset.inter_subset_left
  have up : cut ≤ carry face := fun _ => Finset.inter_subset_right
  have finish : EqvGen (· ≤ ·) (carry face) (OrderHom.const (NerveFace K E) p) :=
    map_fence carry (fun f g h => .rel _ _ (fun s =>
      (show ∀ j, f j ≤ g j from h) (label s))) (fence_pi connected)
  exact ⟨p, .trans _ _ _ initial (.trans _ _ _ (.symm _ _ (.rel _ _ down))
    (.trans _ _ _ (.rel _ _ up) finish))⟩

end HittingFaces

section DominatedVertices

variable {M : Type*} [DecidableEq M] {N : PreAbstractSimplicialComplex M}

/-- A dominated vertex can be removed after any preceding fence, using
only cofaces supported on the vertices that are still present. -/
theorem extend_fence_of_dominated (q : Face N →o Face N)
    (hq : EqvGen (· ≤ ·) OrderHom.id q) (active : Finset M)
    (hactive : ∀ s, (q s).val ⊆ active) {e w : M} (hw : w ∈ active) (hwe : w ≠ e)
    (dominated : ∀ f ∈ N, f ⊆ active → e ∈ f → insert w f ∈ N) :
    ∃ r : Face N →o Face N, EqvGen (· ≤ ·) OrderHom.id r ∧
      ∀ s, (r s).val ⊆ active.erase e := by
  let grow (f : Finset M) := if e ∈ f then insert w f else f
  have leGrow (f : Finset M) : f ⊆ grow f := by
    by_cases he : e ∈ f
    · simpa only [grow, if_pos he] using Finset.subset_insert w f
    · simp only [grow, if_neg he, le_rfl]
  have growMono : Monotone grow := by
    intro f g hfg
    by_cases hef : e ∈ f
    · have heg := hfg hef
      simpa only [grow, if_pos hef, if_pos heg] using Finset.insert_subset_insert w hfg
    · exact (show grow f ⊆ g by simpa only [grow, if_neg hef] using hfg).trans (leGrow g)
  have growFace (s : Face N) : grow (q s).val ∈ N := by
    by_cases he : e ∈ (q s).val
    · simpa only [grow, if_pos he] using dominated (q s).val (q s).property (hactive s) he
    · simpa only [grow, if_neg he] using (q s).property
  have growActive (s : Face N) : grow (q s).val ⊆ active := by
    by_cases he : e ∈ (q s).val
    · simpa only [grow, if_pos he] using Finset.insert_subset_iff.mpr ⟨hw, hactive s⟩
    · simpa only [grow, if_neg he] using hactive s
  have eraseNonempty (s : Face N) : ((grow (q s).val).erase e).Nonempty := by
    by_cases he : e ∈ (q s).val
    · exact ⟨w, Finset.mem_erase.mpr ⟨hwe, by simp [grow, he]⟩⟩
    · simpa only [grow, if_neg he, Finset.erase_eq_of_notMem he] using
        (N.isRelLowerSet_faces (q s).property).1
  let mid : Face N →o Face N :=
    ⟨fun s => ⟨grow (q s).val, growFace s⟩, fun _ _ h => growMono (q.monotone h)⟩
  let r : Face N →o Face N :=
    ⟨fun s => ⟨(grow (q s).val).erase e,
        (N.isRelLowerSet_faces (growFace s)).2 (Finset.erase_subset _ _) (eraseNonempty s)⟩,
      fun _ _ h => Finset.erase_subset_erase e (growMono (q.monotone h))⟩
  have up : q ≤ mid := fun s => leGrow (q s).val
  have down : r ≤ mid := fun _ => Finset.erase_subset _ _
  refine ⟨r, .trans _ _ _ hq (.trans _ _ _ (.rel _ _ up) (.symm _ _ (.rel _ _ down))), ?_⟩
  intro s
  exact Finset.erase_subset_erase e (growActive s)

end DominatedVertices

section ThreeBlockCertificate

private def facets : List (List Nat) := [
   [0, 1, 2, 3, 4], [0, 1, 2, 4, 5], [0, 1, 2, 5, 6],
   [0, 1, 2, 6, 7], [0, 1, 2, 7, 8], [0, 1, 2, 3, 8],
   [1, 2, 3, 4, 8], [0, 2, 3, 4, 5], [0, 1, 4, 5, 6],
   [1, 2, 5, 6, 7], [0, 2, 6, 7, 8], [0, 1, 3, 7, 8],
   [0, 2, 3, 5, 9], [0, 2, 3, 9, 10], [0, 3, 9, 10, 11],
   [0, 3, 9, 11, 12], [0, 3, 9, 12, 13], [0, 3, 5, 9, 13],
   [0, 2, 5, 9, 13], [2, 3, 5, 9, 10], [0, 2, 3, 10, 11],
   [0, 9, 10, 11, 12], [3, 9, 11, 12, 13], [0, 3, 5, 12, 13],
   [2, 3, 5, 10, 14], [2, 3, 5, 14, 15], [2, 3, 14, 15, 16],
   [2, 3, 14, 16, 17], [2, 3, 14, 17, 18], [2, 3, 10, 14, 18],
   [3, 5, 10, 14, 18], [2, 5, 10, 14, 15], [2, 3, 5, 15, 16],
   [3, 14, 15, 16, 17], [2, 14, 16, 17, 18], [2, 3, 10, 17, 18]]

private def marks : List (List Nat) := [
   [2, 11], [2, 13], [3, 5], [3, 7], [3, 14], [4, 6],
   [4, 8], [5, 7], [5, 10], [5, 12], [5, 15], [5, 16],
   [5, 18], [6, 8], [10, 12], [10, 14], [10, 15], [10, 17],
   [11, 13], [14, 15], [14, 16], [14, 17], [14, 18], [15, 17],
   [16, 18]]

private def deletionSteps : List (Nat × Nat) :=
  [(16, 15), (15, 8), (9, 2), (23, 19), (24, 20), (20, 21),
   (11, 10), (10, 19), (21, 4), (22, 8), (12, 8), (4, 2)]

private def bit (v : Nat) : Nat := 1 <<< v

private def mask (vertices : List Nat) : Nat :=
  vertices.foldl (fun acc v => acc ||| bit v) 0

private def subset (s t : Nat) : Bool := (s &&& t) == s

private def contains (f v : Nat) : Bool := (f &&& bit v) != 0

private def erase (f v : Nat) : Nat := f ^^^ (f &&& bit v)

private def nerveFacets : List Nat :=
  let indexed := (marks.map mask).zipIdx
  facets.map fun vertices =>
    let f := mask vertices
    indexed.foldl (fun acc (e, i) => if subset e f then acc ||| bit i else acc) 0

private def runDeletion (initial : List Nat) (steps : List (Nat × Nat)) : List Nat :=
  steps.foldl (fun remaining step => remaining.map (fun f => erase f step.1)) initial

private def checkDeletion (initial : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (e, w) :: rest =>
      (e != w) &&
        initial.all (fun f => !contains f e || initial.any (fun g => subset (f ||| bit w) g)) &&
        checkDeletion (initial.map (fun f => erase f e)) rest

private def terminalFacets : List Nat :=
  [[0], [1], [3], [5], [6], [7], [13], [14], [17], [18], [2, 8], [2, 19], [8, 19]].map mask

private def checkSameComplex (s t : List Nat) : Bool :=
  s.all (fun f => t.any (subset f)) && t.all (fun f => s.any (subset f))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The twelve chosen deletions leave exactly a triangle boundary and ten
isolated marks. The three cycle marks all meet the first facet of block three. -/
theorem three_block_nerve_certificate :
    checkDeletion nerveFacets deletionSteps = true ∧
    checkSameComplex (runDeletion nerveFacets deletionSteps) terminalFacets = true ∧
    ([2, 8, 19].all fun i => (mask (marks[i]!) &&& mask [2, 3, 5, 10, 14]) != 0) = true := by
  decide +kernel

end ThreeBlockCertificate

end D5.S3.Topology.StableCategory.AmbientMarkGate
