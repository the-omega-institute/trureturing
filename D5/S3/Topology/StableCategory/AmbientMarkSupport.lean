/- GID: D5/S3/Topology/StableCategory/AmbientMarkSupport
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/AmbientMarkSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Induced categorical supports contract reduced unions of marked faces. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.AmbientMarkGate

/-! Contract the nerve union map through categorical induced supports. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.AmbientMarkSupport

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open MarkCofaceNerve (NerveFace aboveMarks unionMarks categorical_aboveMarks_iff_unionMarks_nullhomotopic)
open Relation (EqvGen)
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private fence_pi from D5.S3.Topology.StableCategory.ExceptionalEdgeCover

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

/-- Intersect each reduced mark union with a support whose induced face
poset is categorical. The different supports may contain several facets
and use distinct ambient contraction paths. -/
theorem categorical_aboveMarks_of_hitting_supports {ι : Type*} [Finite ι]
    (E : Finset (Face K)) (q : NerveFace K E →o NerveFace K E)
    (hq : EqvGen (· ≤ ·) OrderHom.id q)
    (label : NerveFace K E → ι)
    (labelEq : ∀ ⦃s t⦄, s ≤ t → label s = label t)
    (support : ι → Finset V)
    (hit : ∀ s, ((unionMarks K E (q s)).val ∩ support (label s)).Nonempty)
    (supportCat : ∀ i, Categorical {s : Face K | s.val ⊆ support i})
    (p : Face K) (connected : ∀ c : Face K, EqvGen (· ≤ ·) c p) :
    Categorical (aboveMarks E) := by
  classical
  apply (categorical_aboveMarks_iff_unionMarks_nullhomotopic E).mpr
  let N := NerveFace K E
  let S (i : ι) : Set (Face K) := {s | s.val ⊆ support i}
  let lift (f : N →o N) := (unionMarks K E).comp f
  have start : EqvGen (· ≤ ·) (unionMarks K E) (lift q) := by
    change EqvGen (· ≤ ·) (lift OrderHom.id) (lift q)
    exact map_fence lift (fun _ _ h => .rel _ _ (fun s =>
      (unionMarks K E).monotone (OrderHom.le_def.mp h s))) hq
  let cut : N →o Face K :=
    ⟨fun s => ⟨(lift q s).val ∩ support (label s),
        (K.isRelLowerSet_faces (lift q s).property).2 Finset.inter_subset_left (hit s)⟩,
      fun s t h => Finset.inter_subset_inter ((lift q).monotone h)
        (le_of_eq (congrArg support (labelEq h)))⟩
  have inSupport (s : N) {i : ι} (hi : label s = i) : cut s ∈ S i := by
    change (lift q s).val ∩ support (label s) ⊆ support i
    rw [hi]
    exact Finset.inter_subset_right
  let row (i : ι) (f : S i →o Face K) : N →o Face K := by
    let value (s : N) := if hi : label s = i then f ⟨cut s, inSupport s hi⟩ else p
    refine ⟨value, ?_⟩
    intro s t h
    by_cases hs : label s = i
    · have ht := (labelEq h).symm.trans hs
      simpa only [value, dite_eq_left hs, dite_eq_left ht] using f.monotone (cut.monotone h)
    · have ht := fun ht => hs ((labelEq h).trans ht)
      simp only [value, dite_eq_right hs, dite_eq_right ht, le_rfl]
  let gather (f : ι → (N →o Face K)) : N →o Face K :=
    ⟨fun s => f (label s) s, fun s t h => by
      change f (label s) s ≤ f (label t) t
      rw [labelEq h]
      exact (f (label t)).monotone h⟩
  let initial (i : ι) := row i (OrderEmbedding.subtype (S i)).toOrderHom
  have rowCompare (i : ι) : Monotone (row i) := by
    intro f g h s
    show (if hi : label s = i then f ⟨cut s, inSupport s hi⟩ else p) ≤
      (if hi : label s = i then g ⟨cut s, inSupport s hi⟩ else p)
    by_cases hs : label s = i
    · simpa only [dite_eq_left hs] using OrderHom.le_def.mp h ⟨cut s, inSupport s hs⟩
    · simp only [dite_eq_right hs, le_rfl]
  have rows (i : ι) : EqvGen (· ≤ ·) (initial i) (OrderHom.const N p) := by
    obtain ⟨c, hc⟩ := supportCat i
    have localPath : EqvGen (· ≤ ·) (OrderEmbedding.subtype (S i)).toOrderHom
        (OrderHom.const (S i) p) :=
      .trans _ _ _ hc (map_fence (OrderHom.const (S i))
        (fun _ _ h => .rel _ _ (fun _ => h)) (connected c))
    have constRow : row i (OrderHom.const (S i) p) = OrderHom.const N p := by
      apply DFunLike.ext
      intro s
      change (if hi : label s = i then p else p) = p
      split <;> rfl
    have mapped := map_fence (row i) (fun _ _ h => .rel _ _ (rowCompare i h)) localPath
    rw [constRow] at mapped
    exact mapped
  have gathered : gather initial = cut := by
    apply DFunLike.ext
    intro s
    change (if hi : label s = label s then cut s else p) = cut s
    exact dite_eq_left rfl
  have gatherMono : Monotone gather := by
    intro f g h s
    exact OrderHom.le_def.mp (h (label s)) s
  have finish := map_fence gather (fun _ _ h => .rel _ _ (gatherMono h)) (fence_pi rows)
  change EqvGen (· ≤ ·) (gather initial) (OrderHom.const N p) at finish
  rw [gathered] at finish
  have cutDown : cut ≤ lift q := fun _ => Finset.inter_subset_left
  exact ⟨p, .trans _ _ _ start (.trans _ _ _ (.symm _ _ (.rel _ _ cutDown)) finish)⟩

end D5.S3.Topology.StableCategory.AmbientMarkSupport
