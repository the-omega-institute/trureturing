/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPairCoverage.eight_pairs
   digest: Pair patterns for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FamilyPairProof

namespace CompatibleTriangulations

open Set FiniteMeshChecks

namespace PackedSignSearch

def pattern (row : FamilyRow) : Nat × List Nat := (row.hull % 16,memberCodes row)

def patternPair (P Q : Nat × List Nat) : Bool :=
  P.1 != Q.1 || P.2.any (fun mask => Q.2.contains mask)

def patterns (rows : List FamilyRow) : List (Nat × List Nat) :=
  (rows.map pattern).eraseDups

def checkPairs (rows : List FamilyRow) : Bool :=
  let p := patterns rows
  p.all fun x => p.all fun y => patternPair x y

private theorem pattern_mem {rows : List FamilyRow} {row : FamilyRow} (h : row ∈ rows) :
    pattern row ∈ patterns rows := by
  unfold patterns
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨row,h,rfl⟩)

theorem checkPairs_sound {rows : List FamilyRow} (hAll : checkPairs rows = true)
    {P Q : FamilyRow} (hP : P ∈ rows) (hQ : Q ∈ rows) : usablePair P Q = true := by
  have h1 := List.all_eq_true.mp hAll (pattern P) (pattern_mem hP)
  exact List.all_eq_true.mp h1 (pattern Q) (pattern_mem hQ)

end PackedSignSearch

end CompatibleTriangulations
