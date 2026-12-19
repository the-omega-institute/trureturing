/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/GeometryFromTree
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Orbits/TreeOrbitAll8.treeOrbitEntries8_accepted
   digest: Geometry from tree for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.SignatureTree
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.GeometryFromWitnesses

namespace CompatibleTriangulations

open Set FiniteMeshChecks

namespace PackedSignSearch

theorem geometry_of_tree_orbits (tree : SignatureTree) (rows : List FamilyRow)
    (hRows : rows.map FamilyRow.signs = tree.signatures)
    (verified : ∀ mask ∈ pivotHeads 8 35, ∃ ws,
      checkTreeList tree (checkedPivotTail8 mask) ws = true)
    {p : Fin 8 → CTPoint} (hp : ctGeneral p) (hx : StrictMono (fun i => (p i).1)) :
    ∃ row ∈ rows, ∃ (f : Equiv.Perm (Fin 8)) (mirror : Bool),
      Matches (orientMesh (p ∘ f) mirror) (orderedSign row.signs) := by
  obtain ⟨e,mask,hMask,hBits⟩ := pivotCensus_covers_coordinates hp hx
  rw [pivotCensus_partition 8 35] at hMask
  obtain ⟨headMask,hHead,hTail⟩ := List.mem_flatMap.mp hMask
  obtain ⟨ws,hChecked⟩ := verified headMask hHead
  have hTail' : mask ∈ checkedPivotTail8 headMask := by rwa [checkedPivotTail8_eq]
  obtain ⟨code,hCode,t,hTransform⟩ := checkTreeList_sound tree _ ws hChecked mask hTail'
  rw [← hRows] at hCode
  obtain ⟨row,hRow,rfl⟩ := List.mem_map.mp hCode
  have good := ctGeneral_relabel hp e
  obtain ⟨f,hf⟩ := matchesTransform_sound (by decide) (by decide) good
    (orderedSign_matches good hBits) t hTransform
  have he : (p ∘ e) ∘ f = p ∘ (f.trans e) := by funext i; rfl
  exact ⟨row,hRow,f.trans e,t.reflection,by rwa [he] at hf⟩

theorem compatible_sorted_eight_of_tree_orbits (tree : SignatureTree) (rows : List FamilyRow)
    (hSigns : rows.map FamilyRow.signs = tree.signatures)
    (hRows : rows.all (FamilyRow.check 7) = true)
    (hPairs : checkPairs rows = true)
    (hOrbits : ∀ mask ∈ pivotHeads 8 35, ∃ ws,
      checkTreeList tree (checkedPivotTail8 mask) ws = true)
    {p q : Fin 8 → CTPoint} (hp : ctGeneral p) (hq : ctGeneral q)
    (hxp : StrictMono (fun i => (p i).1)) (hxq : StrictMono (fun i => (q i).1))
    (hh : (ctBoundary p).ncard = (ctBoundary q).ncard) :
    ∃ e : Fin 8 ≃ Fin 8, ctCompatible p (q ∘ e) := by
  obtain ⟨P,hP,f,r,hFP⟩ := geometry_of_tree_orbits tree rows hSigns hOrbits hp hxp
  obtain ⟨Q,hQ,g,s,hFQ⟩ := geometry_of_tree_orbits tree rows hSigns hOrbits hq hxq
  exact usablePair_oriented P Q hp hq f g r s hFP hFQ
    (List.all_eq_true.mp hRows P hP) (List.all_eq_true.mp hRows Q hQ)
    hh (checkPairs_sound hPairs hP hQ)

end PackedSignSearch

end CompatibleTriangulations
