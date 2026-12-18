/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshCertificates
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh certificates for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.SeedConstruction

namespace CompatibleTriangulations

open Set

theorem SeedConstruction.transport {I : Type} {p q : I → CTPoint}
    (hp : ctGeneral p) (hSign : ctSameOrderType p q) {V : Set I} {T : Set (Set I)}
    (h : SeedConstruction p V T) : SeedConstruction q V T := by
  have nonzero (a b c : I) (h : ctDet (p a) (p b) (p c) ≠ 0) :
      ctDet (q a) (q b) (q c) ≠ 0 := by
    rcases lt_or_gt_of_ne h with hn | hn
    · exact ((hSign a b c).2.mp hn).ne
    · exact ((hSign a b c).1.mp hn).ne'
  induction h with
  | triangle a b c h => exact .triangle a b c (nonzero a b c h)
  | extend a b d hab ha hb hd hOld hLeft hRight _ ih =>
      refine .extend a b d hab ha hb ((hSign a b d).2.mp hd) ?_ ?_ ?_ ih
      · exact fun i hi => le_of_not_gt (fun e => (not_lt_of_ge (hOld i hi)) ((hSign a b i).2.mpr e))
      · exact fun i hi => le_of_not_gt (fun e => (not_lt_of_ge (hLeft i hi)) ((hSign d a i).1.mpr e))
      · exact fun i hi => le_of_not_gt (fun e => (not_lt_of_ge (hRight i hi)) ((hSign b d i).1.mpr e))
  | @split V T a b c d hab hbc hca hd hOld hInside _ ih =>
      exact .split a b c d hab hbc hca hd hOld
        ((labelled_triangle_membership_of_same_order_type p q hSign
          (hp.2 a b c hab hbc hca) d).mp hInside) ih

/-- A sequence of verified flips from a mesh assembled by hull ears and insertions. -/
inductive MeshCertificate {I : Type} (p : I → CTPoint) : Set (Set I) → Prop where
  | seed {T : Set (Set I)} (h : SeedConstruction p univ T) : MeshCertificate p T
  | flip {T : Set (Set I)} (a b c d : I)
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (hCross : (openSegment ℝ (p a) (p c) ∩ openSegment ℝ (p b) (p d)).Nonempty)
      (hFaces : ∀ U ∈ T, U ≠ {a,b,c} ∧ U ≠ {a,c,d})
      (h : MeshCertificate p (insert {a,b,c} (insert {a,c,d} T))) :
      MeshCertificate p (insert {b,c,d} (insert {b,d,a} T))

theorem MeshCertificate.mesh {I : Type} {p : I → CTPoint} (hp : ctGeneral p)
    {T : Set (Set I)} (h : MeshCertificate p T) :
    ctMesh p (convexHull ℝ (range p)) T := by
  induction h with
  | seed h => exact h.mesh hp
  | flip a b c d hab hac had hbc hbd hcd hCross hFaces _ ih =>
      exact ctMesh_flip hp hab hac had hbc hbd hcd ih hCross hFaces

theorem MeshCertificate.transport {I : Type} {p q : I → CTPoint}
    (hp : ctGeneral p) (hq : ctGeneral q)
    (hSign : ctSameOrderType p q) {T : Set (Set I)} (h : MeshCertificate p T) :
    MeshCertificate q T := by
  induction h with
  | seed h => exact .seed (h.transport hp hSign)
  | flip a b c d hab hac had hbc hbd hcd hCross hFaces _ ih =>
      have hCross' := (openSegment_crossing_of_sameOrderType hp hq hSign
          hac hab had hbc.symm hbd).mp hCross
      exact .flip a b c d hab hac had hbc hbd hcd hCross' hFaces ih

theorem MeshCertificate.compatible {I : Type} {p q : I → CTPoint}
    (hp : ctGeneral p) (hq : ctGeneral q)
    {T : Set (Set I)} (hP : MeshCertificate p T) (hQ : MeshCertificate q T) :
    ctCompatible p q := ⟨T,hP.mesh hp,hQ.mesh hq⟩

end CompatibleTriangulations
