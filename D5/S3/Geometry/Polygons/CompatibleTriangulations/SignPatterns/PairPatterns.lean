/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PairPatterns
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPairCoverage.eight_pairs
   digest: Pair patterns for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.OrbitCoverage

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

theorem sortedCompatible_of_census {n : Nat} (hn : 3 ≤ n+1) (h8 : n+1 ≤ 8)
    (rows : List FamilyRow) (hRows : rows.all (FamilyRow.check n) = true)
    (hCover : coverCensus (n+1) rows = true) (hPairs : checkPairs rows = true)
    {p q : Fin (n+1) → CTPoint} (hp : ctGeneral p) (hq : ctGeneral q)
    (hxp : StrictMono (fun i => (p i).1)) (hxq : StrictMono (fun i => (q i).1))
    (hHull : (ctBoundary p).ncard = (ctBoundary q).ncard) :
    ∃ e : Fin (n+1) ≃ Fin (n+1), ctCompatible p (q ∘ e) := by
  have : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨P,hP,f,r,hFP⟩ := coverCensus_sound hn h8 rows hCover hp hxp
  obtain ⟨Q,hQ,g,s,hFQ⟩ := coverCensus_sound hn h8 rows hCover hq hxq
  exact usablePair_oriented P Q hp hq f g r s hFP hFQ
    (List.all_eq_true.mp hRows P hP) (List.all_eq_true.mp hRows Q hQ)
    hHull (checkPairs_sound hPairs hP hQ)

end PackedSignSearch

end CompatibleTriangulations
