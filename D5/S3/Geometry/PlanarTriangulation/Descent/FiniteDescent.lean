/- GID: D5/S3/Geometry/PlanarTriangulation/Descent/FiniteDescent
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal finite descent lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Flip.DiagonalSwap

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

theorem finite_meshes {P : Set Point} (hP : P.Finite) : Finite (Mesh P) := by
  classical
  let F : Finset Point := hP.toFinset
  let faceSet : Finset (Finset Point) := F.powerset
  let faceImage := faceSet.image (fun A : Finset Point => (A : Set Point))
  have cover (T : Mesh P) : T.val ⊆ (faceImage : Set (Set Point)) := by
    intro A ha
    have hs : A ⊆ P := (T.property.1 A ha).1
    let A' := (hP.subset hs).toFinset
    have hA : (A' : Set Point) = A := Set.Finite.coe_toFinset _
    rw [Finset.mem_coe]
    refine Finset.mem_image.mpr ⟨A',Finset.mem_powerset.mpr ?_,hA⟩
    intro x hx
    have h : x ∈ (A' : Set Point) := hx
    rw [hA] at h
    exact (hP.mem_toFinset).mpr (hs h)
  let f (T : Mesh P) : Set (↥faceImage) := Subtype.val ⁻¹' T.val
  have inj : Function.Injective f := by
    intro A B h
    apply Subtype.ext
    ext S
    constructor
    · intro hS
      have h1 : (⟨S,cover A hS⟩ : ↥faceImage) ∈ f A := hS
      rw [h] at h1
      exact h1
    · intro hS
      have h1 : (⟨S,cover B hS⟩ : ↥faceImage) ∈ f B := hS
      rw [← h] at h1
      exact h1
  exact Finite.of_injective f inj

end D5.S3.Geometry.PlanarTriangulation
