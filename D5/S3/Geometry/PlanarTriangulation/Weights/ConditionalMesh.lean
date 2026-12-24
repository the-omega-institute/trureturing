/- GID: D5/S3/Geometry/PlanarTriangulation/Weights/ConditionalMesh
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal conditional mesh lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Weights.OptimalCover

namespace D5.S3.Geometry.PlanarTriangulation

open Finset Set

/-- Generic heights and strictly exposed vertices produce a full mesh. -/
theorem mesh_of_exposed_heights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p) (h : ι → ℝ)
    (hg : GeneralHeights p h)
    (hind : ∀ S : Finset ι, S.card ≤ 3 → AffineIndependent ℝ (fun i : S => p i))
    (hinterior : (interior (convexHull ℝ (Set.range p))).Nonempty)
    (hvertex : ∀ i, ∀ w, represents p (p i) w → h i ≤ ∑ j, w j * h j) :
    ∃ T, FullMesh (Set.range p) T := by
  classical
  let T : Set (Set Point) := { A | ∃ S : Finset ι, S.card = 3 ∧
    OptimalFace p h S ∧ A = p '' (S : Set ι)}
  have hull := hull_of_optimal_triangles p hp h hg hinterior
  refine ⟨T,?_,?_,?_,?_⟩
  · rintro A ⟨S,hc,_,rfl⟩
    exact ⟨image_subset_range _ _, by rw [ncard_image_of_injective _ hp]; simpa using hc⟩
  · rintro a ⟨i,rfl⟩
    obtain ⟨S,hS,hOpt,hx⟩ := hull (p i) (subset_convexHull ℝ _ (mem_range_self i))
    obtain ⟨u,hu,huS⟩ := weights_from_supported_hull p hp S hx
    obtain ⟨x,v,hv,hvp,hvm⟩ := hOpt
    have hum (w : ι → ℝ) (hw : represents p (p i) w) :
        (∑ j, u j * h j) ≤ ∑ j, w j * h j :=
      propagate_optimal_weights p h S hv hvp hvm hu huS w hw
    let d (j : ι) : ℝ := if j = i then 1 else 0
    have hd : represents p (p i) d := by
      refine ⟨fun j => by dsimp [d]; split <;> norm_num, by simp [d],?_⟩
      simp [d,ite_smul]
    have hdm (w : ι → ℝ) (hw : represents p (p i) w) :
        (∑ j, d j * h j) ≤ ∑ j, w j * h j := by
      simpa [d,ite_mul] using hvertex i w hw
    have he := unique_min_height p h hg hind hu hd hum hdm
    have hi : i ∈ S := by
      by_contra hn
      have hd0 := huS i hn
      rw [he] at hd0
      simp [d] at hd0
    exact ⟨p '' (S : Set ι),⟨S,hS,⟨x,v,hv,hvp,hvm⟩,rfl⟩,⟨i,hi,rfl⟩⟩
  · intro x hx
    obtain ⟨S,hS,hOpt,hx⟩ := hull x hx
    exact ⟨p '' (S : Set ι),⟨S,hS,hOpt,rfl⟩,hx⟩
  · rintro A ⟨S,_,hS,rfl⟩ B ⟨U,_,hU,rfl⟩
    rw [optimal_faces_meet_face_to_face p hp h hg hind hS hU,Finset.coe_inter,Set.image_inter hp]

end D5.S3.Geometry.PlanarTriangulation
