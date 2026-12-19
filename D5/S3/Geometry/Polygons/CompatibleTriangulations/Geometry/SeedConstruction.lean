/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/SeedConstruction
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Seed construction for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshHullExtension

namespace CompatibleTriangulations

open Set

private theorem ctArea_insert_eq_of_mem {I : Type} {p : I → CTPoint} {V : Set I}
    {d : I} (h : p d ∈ ctArea p V) : ctArea p (insert d V) = ctArea p V := by
  unfold ctArea at *
  rw [image_insert_eq]
  exact Subset.antisymm
    (convexHull_min (insert_subset h (subset_convexHull _ _)) (convex_convexHull _ _))
    (convexHull_mono (subset_insert _ _))

/-- A seed mesh can be constructed by a triangle, by adding an ear to the hull,
or by inserting a previously unused point into one of its triangles. -/
inductive SeedConstruction {I : Type} (p : I → CTPoint) :
    Set I → Set (Set I) → Prop where
  | triangle (a b c : I) (h : ctDet (p a) (p b) (p c) ≠ 0) :
      SeedConstruction p {a,b,c} {{a,b,c}}
  | extend {V : Set I} {T : Set (Set I)} (a b d : I)
      (hab : a ≠ b) (ha : a ∈ V) (hb : b ∈ V)
      (hd : ctDet (p a) (p b) (p d) < 0)
      (hOld : ∀ i ∈ V, 0 ≤ ctDet (p a) (p b) (p i))
      (hLeft : ∀ i ∈ V, ctDet (p d) (p a) (p i) ≤ 0)
      (hRight : ∀ i ∈ V, ctDet (p b) (p d) (p i) ≤ 0)
      (h : SeedConstruction p V T) :
      SeedConstruction p (insert d V) (insert {a,b,d} T)
  | split {V : Set I} {T : Set (Set I)} (a b c d : I)
      (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hd : d ∉ V)
      (hOld : ({a,b,c} : Set I) ∉ T)
      (hInside : p d ∈ ctArea p {a,b,c})
      (h : SeedConstruction p V (insert {a,b,c} T)) :
      SeedConstruction p (insert d V)
        (insert {a,b,d} (insert {b,c,d} (insert {c,a,d} T)))

theorem SeedConstruction.partialMesh {I : Type} {p : I → CTPoint}
    (hp : ctGeneral p) {V : Set I} {T : Set (Set I)} (h : SeedConstruction p V T) :
    ctPartialMesh p (ctArea p V) V T := by
  induction h with
  | triangle a b c h => exact ctPartialMesh_single h
  | extend a b d hab ha hb hd hOld hLeft hRight _ ih =>
      exact ctPartialMesh_add_hull_triangle hp hab ha hb hd hOld hLeft hRight ih
  | @split V T a b c d hab hbc hca hd hOld hInside _ ih =>
      have hface : ({a,b,c} : Set I) ∈ insert ({a,b,c} : Set I) T := mem_insert _ _
      have inV : ({a,b,c} : Set I) ⊆ V := fun i hi => (ih.2.1 i).mpr ⟨_,hface,hi⟩
      have allInside : p d ∈ ctArea p V := convexHull_mono (image_mono inV) hInside
      have distinct (i : I) (hi : i ∈ ({a,b,c} : Set I)) : i ≠ d :=
        fun e => hd (e ▸ inV hi)
      have had := distinct a (by simp)
      have hbd := distinct b (by simp)
      have hcd := distinct c (by simp)
      rw [ctArea_face_triangle] at hInside
      obtain ⟨u,v,w,hu,hv,hw,hs,he⟩ := (inTriangle_iff_barycentric _ _ _ _).mp hInside
      obtain ⟨hdab,hdbc,hdca⟩ := det_subdivision _ _ _ _ u v w hs he
      have positive (t s y : ℝ) (ht : 0 ≤ t) (hy : y ≠ 0) (h : y = t*s) : 0 < t := by
        refine lt_of_le_of_ne ht ?_
        rintro rfl
        exact hy (by simpa using h)
      have hu' := positive u _ _ hu (hp.2 _ _ _ hbc hcd hbd.symm) hdbc
      have hv' := positive v _ _ hv (hp.2 _ _ _ hca had hcd.symm) hdca
      have hw' := positive w _ _ hw (hp.2 _ _ _ hab hbd had.symm) hdab
      rw [ctArea_insert_eq_of_mem allInside]
      exact ctPartialMesh_subdivide hp hab hbc hca hd ih hOld u v w hu' hv' hw' hs he

theorem SeedConstruction.mesh {I : Type} {p : I → CTPoint} (hp : ctGeneral p)
    {T : Set (Set I)} (h : SeedConstruction p univ T) :
    ctMesh p (convexHull ℝ (range p)) T := by
  have mesh := ctMesh_of_ctPartialMesh hp.1 (h.partialMesh hp)
  simpa only [ctArea,image_univ] using mesh

end CompatibleTriangulations
