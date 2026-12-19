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

end CompatibleTriangulations
