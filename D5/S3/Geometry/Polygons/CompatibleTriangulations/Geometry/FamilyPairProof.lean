/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/FamilyPairProof
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Family pair proof for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FamilyRows

namespace CompatibleTriangulations

open Set FiniteMeshChecks

namespace PackedSignSearch

def memberCodes (row : FamilyRow) : List Nat := row.items.map Prod.fst

def usablePair (P Q : FamilyRow) : Bool :=
  P.hull % 16 != Q.hull % 16 ||
    (memberCodes P).any (fun mask => (memberCodes Q).contains mask)

theorem usablePair_sound {n : Nat} [Nontrivial (Fin (n+1))]
    {p q : Fin (n+1) → CTPoint} (P Q : FamilyRow)
    (hp : ctGeneral p) (hq : ctGeneral q)
    (hP : Matches p (orderedSign P.signs)) (hQ : Matches q (orderedSign Q.signs))
    (hCheckP : P.check n = true) (hCheckQ : Q.check n = true)
    (hHull : (ctBoundary p).ncard = (ctBoundary q).ncard)
    (hPair : usablePair P Q = true) :
    ∃ f : Fin (n+1) ≃ Fin (n+1), ctCompatible p (q ∘ f) := by
  have hHull' := (P.check_hull hp hP hCheckP).symm.trans
    (hHull.trans (Q.check_hull hq hQ hCheckQ))
  unfold usablePair at hPair
  simp only [hHull', bne_self_eq_false, Bool.false_or] at hPair
  obtain ⟨code,hU,hV⟩ := List.any_eq_true.mp hPair
  obtain ⟨⟨_,wP⟩,hwP,rfl⟩ := List.mem_map.mp hU
  obtain ⟨⟨_,wQ⟩,hwQ,hCodeQ⟩ := List.mem_map.mp (List.contains_iff_mem.mp hV)
  simp only at hCodeQ
  subst_vars
  obtain ⟨f,hMeshP⟩ := P.check_sound hp hP hCheckP ⟨wP,hwP⟩
  obtain ⟨g,hMeshQ⟩ := Q.check_sound hq hQ hCheckQ ⟨wQ,hwQ⟩
  exact compatible_of_relabelled_meshes f g hMeshP hMeshQ

theorem usablePair_oriented {n : Nat} [Nontrivial (Fin (n+1))]
    {p q : Fin (n+1) → CTPoint} (P Q : FamilyRow)
    (hp : ctGeneral p) (hq : ctGeneral q)
    (f g : Equiv.Perm (Fin (n+1))) (r s : Bool)
    (hP : Matches (orientMesh (p ∘ f) r) (orderedSign P.signs))
    (hQ : Matches (orientMesh (q ∘ g) s) (orderedSign Q.signs))
    (hCheckP : P.check n = true) (hCheckQ : Q.check n = true)
    (hHull : (ctBoundary p).ncard = (ctBoundary q).ncard)
    (hPair : usablePair P Q = true) :
    ∃ e : Fin (n+1) ≃ Fin (n+1), ctCompatible p (q ∘ e) := by
  let p' := orientMesh (p ∘ f) r
  let q' := orientMesh (q ∘ g) s
  have pHull : (ctBoundary p').ncard = (ctBoundary p).ncard := by
    exact (congrArg ncard (ctBoundary_orientMesh r)).trans (ctBoundary_ncard_relabel p f)
  have qHull : (ctBoundary q').ncard = (ctBoundary q).ncard := by
    exact (congrArg ncard (ctBoundary_orientMesh s)).trans (ctBoundary_ncard_relabel q g)
  have hp' := ctGeneral_orientMesh (ctGeneral_relabel hp f) r
  have hq' := ctGeneral_orientMesh (ctGeneral_relabel hq g) s
  have hHull' := pHull.trans (hHull.trans qHull.symm)
  have hHullPQ := (P.check_hull hp' hP hCheckP).symm.trans
    (hHull'.trans (Q.check_hull hq' hQ hCheckQ))
  simp only [usablePair,hHullPQ,bne_self_eq_false,Bool.false_or] at hPair
  obtain ⟨code,hU,hV⟩ := List.any_eq_true.mp hPair
  have present (X : FamilyRow) (h : code ∈ memberCodes X) : ∃ w, (code,w) ∈ X.items := by
    obtain ⟨⟨d,w⟩,hw,rfl⟩ := List.mem_map.mp h
    exact ⟨w,hw⟩
  obtain ⟨u,hU'⟩ := P.check_sound hp' hP hCheckP (present _ hU)
  obtain ⟨v,hV'⟩ := Q.check_sound hq' hQ hCheckQ (present _ (List.contains_iff_mem.mp hV))
  have orient_comp (k : Fin (n+1) → CTPoint) (t : Bool) (e : Equiv.Perm (Fin (n+1))) :
      orientMesh k t ∘ e = orientMesh (k ∘ e) t := by cases t <;> rfl
  have undo {k : Fin (n+1) → CTPoint} (t : Bool) (w : Equiv.Perm (Fin (n+1)))
      (F : Set (Set (Fin (n+1))))
      (h : ctMesh (orientMesh k t ∘ w) (convexHull ℝ (range (orientMesh k t))) F) :
      ctMesh (k ∘ w) (convexHull ℝ (range k)) F := by
    rw [← Function.Surjective.range_comp w.surjective, orient_comp] at h
    have restored := (ctMesh_orientMesh_iff t).mp h
    rwa [Function.Surjective.range_comp w.surjective] at restored
  have resultP := undo r u _ hU'
  have resultQ := undo s v _ hV'
  rw [Function.Surjective.range_comp f.surjective] at resultP
  rw [Function.Surjective.range_comp g.surjective] at resultQ
  exact compatible_of_relabelled_meshes (u.trans f) (v.trans g) resultP resultQ

end PackedSignSearch

end CompatibleTriangulations
