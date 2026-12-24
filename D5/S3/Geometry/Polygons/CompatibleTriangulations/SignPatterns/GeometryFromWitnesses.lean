/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/GeometryFromWitnesses
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Geometry from witnesses for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.ExplicitOrbitData

namespace CompatibleTriangulations

open Set FiniteMeshChecks

namespace PackedSignSearch

theorem compatible_sorted_of_orbit_lists {n depth : Nat}
    (lo : 3 ≤ n+1) (hi : n+1 ≤ 8) (rows : List FamilyRow)
    (hRows : rows.all (FamilyRow.check n) = true)
    (hPairs : checkPairs rows = true)
    (hOrbits : ∀ mask ∈ pivotHeads (n+1) depth, ∃ ws,
      checkOrbitList n rows.toArray (pivotTail (n+1) depth mask) ws = true)
    {p q : Fin (n+1) → CTPoint} (hp : ctGeneral p) (hq : ctGeneral q)
    (hxp : StrictMono (fun i => (p i).1)) (hxq : StrictMono (fun i => (q i).1))
    (hh : (ctBoundary p).ncard = (ctBoundary q).ncard) :
    ∃ e : Fin (n+1) ≃ Fin (n+1), ctCompatible p (q ∘ e) := by
  have : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨P,hP,f,r,hFP⟩ := geometry_of_orbit_lists lo hi rows hOrbits hp hxp
  obtain ⟨Q,hQ,g,s,hFQ⟩ := geometry_of_orbit_lists lo hi rows hOrbits hq hxq
  exact usablePair_oriented P Q hp hq f g r s hFP hFQ
    (List.all_eq_true.mp hRows P hP) (List.all_eq_true.mp hRows Q hQ)
    hh (checkPairs_sound hPairs hP hQ)

end PackedSignSearch

end CompatibleTriangulations
