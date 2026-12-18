/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PackedMeshBridge
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Packed mesh bridge for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PackedSigns

namespace CompatibleTriangulations

open Set
open FiniteMeshChecks

namespace PackedSignSearch

theorem matches_relabel_reflect {n : Nat} {p : Fin n → CTPoint}
    {s t : Positive (Fin n)} (hm : Matches p s) (hp : ctGeneral p)
    (f : Equiv.Perm (Fin n)) (mirror : Bool)
    (h : ∀ a b c, a ≠ b → b ≠ c → c ≠ a →
        t a b c = (s (f a) (f b) (f c) != mirror)) :
    Matches (orientMesh (p ∘ f) mirror) t := by
  intro a b c hab hbc hca
  rw [h a b c hab hbc hca]
  have hab' := f.injective.ne hab
  have hbc' := f.injective.ne hbc
  have hca' := f.injective.ne hca
  cases mirror
  · simpa [orientMesh] using hm (f a) (f b) (f c) hab' hbc' hca'
  · change ((s (f a) (f b) (f c) != true) = true ↔
      0 < ctDet (meshReflection (p (f a))) (meshReflection (p (f b)))
        (meshReflection (p (f c))))
    rw [ctDet_meshReflection, neg_pos]
    cases he : s (f a) (f b) (f c)
    · exact iff_of_true rfl (turned_negative hp hm hab' hbc' hca' he)
    · exact iff_of_false (by decide) (not_lt_of_ge ((hm _ _ _ hab' hbc' hca').mp he).le)

theorem compatible_of_relabelled_certificates {n : Nat}
    {p q : Fin n → CTPoint} (f g : Equiv.Perm (Fin n))
    (r s : Bool) (T : Faces (Fin n))
    (hp : ctGeneral p) (hq : ctGeneral q)
    (hP : MeshCertificate (orientMesh (p ∘ f) r) (labels T))
    (hQ : MeshCertificate (orientMesh (q ∘ g) s) (labels T)) :
    ∃ e : Fin n ≃ Fin n, ctCompatible p (q ∘ e) := by
  have hmP := (ctMesh_orientMesh_iff r).mp
    (hP.mesh (ctGeneral_orientMesh (ctGeneral_relabel hp f) r))
  have hmQ := (ctMesh_orientMesh_iff s).mp
    (hQ.mesh (ctGeneral_orientMesh (ctGeneral_relabel hq g) s))
  obtain h' := ctCompatible_relabel (p ∘ f) (q ∘ g) f.symm ⟨labels T,hmP,hmQ⟩
  refine ⟨f.symm.trans g,?_⟩
  have hc : (p ∘ f) ∘ f.symm = p := funext fun x => congrArg p (f.apply_symm_apply x)
  have hd : (q ∘ g) ∘ f.symm = q ∘ (f.symm.trans g) := by
    funext i
    rfl
  simpa only [hc,hd] using h'

end PackedSignSearch

end CompatibleTriangulations
