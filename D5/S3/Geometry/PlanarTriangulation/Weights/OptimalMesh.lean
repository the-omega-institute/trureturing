/- GID: D5/S3/Geometry/PlanarTriangulation/Weights/OptimalMesh
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal optimal mesh lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Weights.OptimalFaces

namespace D5.S3.Geometry.PlanarTriangulation

open Finset Set

theorem weights_from_supported_hull {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p) (S : Finset ι) {x : Point}
    (hx : x ∈ convexHull ℝ (p '' (S : Set ι))) :
    ∃ w, represents p x w ∧ supportedOn S w := by
  classical
  let P := S.image p
  have hp' : (P : Set Point) = p '' (S : Set ι) := by simp [P]
  obtain ⟨v,h0,h1,h2⟩ := (Finset.mem_convexHull' (R := ℝ)).mp (hp'.symm ▸ hx)
  let w (i : ι) : ℝ := if i ∈ S then v (p i) else 0
  have hout (i : ι) (hi : i ∉ S) : w i = 0 := ite_eq_right hi
  refine ⟨w,⟨?_,?_,?_⟩,hout⟩
  · intro i
    by_cases hi : i ∈ S
    · simpa only [w, ite_eq_left hi] using h0 _ (mem_image_of_mem p hi)
    · rw [hout i hi]
  · calc
      (∑ i, w i) = ∑ i ∈ S, w i := (sum_subset (subset_univ S) (fun i _ => hout i)).symm
      _ = ∑ i ∈ P, v i := by
        rw [sum_image (fun _ _ _ _ e => hp e)]
        exact sum_congr rfl (fun i hi => ite_eq_left hi)
      _ = 1 := h1
  · have hzero (i : ι) (hi : i ∉ S) : w i • p i = 0 := by rw [hout i hi,zero_smul]
    calc
      (∑ i, w i • p i) = ∑ i ∈ S, w i • p i :=
        (sum_subset (subset_univ S) (fun i _ => hzero i)).symm
      _ = ∑ i ∈ P, v i • i := by
        rw [sum_image (fun _ _ _ _ e => hp e)]
        exact sum_congr rfl (fun i hi => by rw [show w i = v (p i) from ite_eq_left hi])
      _ = x := h2

theorem supported_hull_from_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (S : Finset ι) {x : Point} {w : ι → ℝ}
    (hw : represents p x w) (hs : supportedOn S w) :
    x ∈ convexHull ℝ (p '' (S : Set ι)) := by
  classical
  have h1 : ∑ i : S, w i = 1 := by
    rw [univ_eq_attach,sum_attach]
    exact (sum_subset (subset_univ S) (fun i _ => hs i)).trans hw.2.1
  let g (i : ι) := w i • p i
  have h2 : ∑ i : S, g i = x := by
    rw [univ_eq_attach,sum_attach]
    exact (sum_subset (subset_univ S) (fun i _ hi => by simp [g,hs i hi])).trans hw.2.2
  exact mem_convexHull_of_exists_fintype (fun i : S => w i) (fun i : S => p i)
    (fun i => hw.1 i) h1 (fun i => ⟨i,i.property,rfl⟩) h2

def OptimalFace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (h : ι → ℝ) (S : Finset ι) : Prop :=
  ∃ x w, represents p x w ∧ (∀ i ∈ S, 0 < w i) ∧
    ∀ u, represents p x u → (∑ i, w i * h i) ≤ (∑ i, u i * h i)

/-- Any two faces obtained from unique least-height representations
    intersect precisely in the hull of their common vertices. -/
theorem optimal_faces_meet_face_to_face {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p) (h : ι → ℝ)
    (hg : GeneralHeights p h)
    (hind : ∀ S : Finset ι, S.card ≤ 3 → AffineIndependent ℝ (fun i : S => p i))
    {S T : Finset ι} (hS : OptimalFace p h S) (hT : OptimalFace p h T) :
    convexHull ℝ (p '' (S : Set ι)) ∩ convexHull ℝ (p '' (T : Set ι)) =
      convexHull ℝ (p '' ((S ∩ T : Finset ι) : Set ι)) := by
  refine Subset.antisymm ?_ (subset_inter
    (convexHull_mono (image_mono (by simp))) (convexHull_mono (image_mono (by simp))))
  intro x hx
  obtain ⟨a,ha,haS⟩ := weights_from_supported_hull p hp S hx.1
  obtain ⟨b,hb,hbT⟩ := weights_from_supported_hull p hp T hx.2
  obtain ⟨y,v,hv,hvpos,hvmin⟩ := hS
  obtain ⟨z,w,hw,hwpos,hwmin⟩ := hT
  have ham := fun u hu => propagate_optimal_weights p h S hv hvpos hvmin ha haS u hu
  have hbm := fun u hu => propagate_optimal_weights p h T hw hwpos hwmin hb hbT u hu
  have eq := unique_min_height p h hg hind ha hb ham hbm
  apply supported_hull_from_weights p (S ∩ T) ha
  intro i hi
  by_cases him : i ∈ S
  · rw [eq]
    exact hbT i (fun hit => hi (mem_inter.mpr ⟨him,hit⟩))
  · exact haS i him

end D5.S3.Geometry.PlanarTriangulation
