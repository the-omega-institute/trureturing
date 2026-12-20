/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PivotOrbit
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/PivotSmall.pivot6
   digest: Pivot orbit for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.FastOrbitCoverage
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PivotCensus
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PairPatterns

namespace CompatibleTriangulations

open Set FiniteMeshChecks

namespace PackedSignSearch

def checkPivotCoverage (n : Nat) (rows : List FamilyRow) : Bool :=
  let index := rowIndex rows
  let data := rows.toArray
  (pivotCensus (n+1)).all
    (fun mask => (fastCoveringTransform (n:=n+1) mask index data).isSome)

theorem checkPivotCoverage_sound {n : Nat} (lo : 3 ≤ n+1) (hi : n+1 ≤ 8)
    (rows : List FamilyRow) (verified : checkPivotCoverage n rows = true)
    {p : Fin (n+1) → CTPoint} (hp : ctGeneral p) (hx : StrictMono (fun i => (p i).1)) :
    ∃ row ∈ rows, ∃ (f : Equiv.Perm (Fin (n+1))) (mirror : Bool),
      Matches (orientMesh (p ∘ f) mirror) (orderedSign row.signs) := by
  obtain ⟨e,mask,hm,hBits⟩ := pivotCensus_covers_coordinates hp hx
  have matchInput := orderedSign_matches (ctGeneral_relabel hp e) hBits
  change ((pivotCensus (n+1)).all
    (fun mask => (fastCoveringTransform (n:=n+1) mask (rowIndex rows) rows.toArray).isSome)) =
    true at verified
  have present := List.all_eq_true.mp verified mask hm
  cases hr : fastCoveringTransform (n:=n+1) mask (rowIndex rows) rows.toArray with
  | none => simp [hr] at present
  | some out =>
    obtain ⟨row,t⟩ := out
    obtain ⟨mem, matched⟩ := fastCoveringTransform_sound lo hi mask _ _ hr
    obtain ⟨f,hf⟩ := matchesTransform_sound lo hi (ctGeneral_relabel hp e) matchInput t matched
    have he : (p ∘ e) ∘ f = p ∘ (f.trans e) := by funext i; rfl
    exact ⟨row, by simpa using mem, f.trans e, t.reflection, by rwa [he] at hf⟩

theorem sortedCompatible_of_pivotCensus {n : Nat} (hn : 3 ≤ n+1) (h8 : n+1 ≤ 8)
    (rows : List FamilyRow) (hRows : rows.all (FamilyRow.check n) = true)
    (hCover : checkPivotCoverage n rows = true) (hPairs : checkPairs rows = true)
    {p q : Fin (n+1) → CTPoint} (hp : ctGeneral p) (hq : ctGeneral q)
    (hxp : StrictMono (fun i => (p i).1)) (hxq : StrictMono (fun i => (q i).1))
    (hHull : (ctBoundary p).ncard = (ctBoundary q).ncard) :
    ∃ e : Fin (n+1) ≃ Fin (n+1), ctCompatible p (q ∘ e) := by
  have : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨P,hP,f,r,hFP⟩ := checkPivotCoverage_sound hn h8 rows hCover hp hxp
  obtain ⟨Q,hQ,g,s,hFQ⟩ := checkPivotCoverage_sound hn h8 rows hCover hq hxq
  exact usablePair_oriented P Q hp hq f g r s hFP hFQ
    (List.all_eq_true.mp hRows P hP) (List.all_eq_true.mp hRows Q hQ)
    hHull (checkPairs_sound hPairs hP hQ)

end PackedSignSearch

end CompatibleTriangulations
