/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/FastOrbitCoverage
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Fast orbit coverage for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.CensusPartition
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PackedTransformCheck

namespace CompatibleTriangulations

open FiniteMeshChecks

namespace PackedSignSearch

def readRowIndex (index : Array (Nat × Nat)) (key : Nat) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, first, stop =>
    if first < stop then
      let middle := (first+stop)/2
      match index[middle]? with
      | none => none
      | some (entry, row) =>
        if entry == key then some row
        else if entry < key then readRowIndex index key fuel (middle+1) stop
        else readRowIndex index key fuel first middle
    else none

def fastCoveringTransform {n : Nat} (mask : Nat)
    (index : Array (Nat × Nat)) (rows : Array FamilyRow) : Option (FamilyRow × Transform n) :=
  (canonicalCandidates (n:=n) mask).findSome? fun transform => do
    let key := packTransformed mask transform
    let offset ← readRowIndex index key (Nat.log2 index.size + 2) 0 index.size
    let row ← rows[offset]?
    if key == row.signs && decide (Function.Injective transform.labels) then
      some (row,transform)
    else none

theorem fastCoveringTransform_sound {n : Nat} (lo : 3 ≤ n) (hi : n ≤ 8) (mask : Nat)
    (index : Array (Nat × Nat)) (rows : Array FamilyRow)
    {row : FamilyRow} {transform : Transform n}
    (h : fastCoveringTransform mask index rows = some (row,transform)) :
    row ∈ rows ∧ matchesTransform mask row.signs transform = true := by
  unfold fastCoveringTransform at h
  obtain ⟨_,x,_,_,hx,_⟩ := List.findSome?_eq_some_iff.mp h
  simp only [Option.bind_eq_bind] at hx
  generalize hIndex : readRowIndex index (packTransformed mask x)
    (Nat.log2 index.size + 2) 0 index.size = choice at hx
  cases choice with
  | none => contradiction
  | some offset =>
    cases hr : rows[offset]? with
    | none => simp [hr] at hx
    | some found =>
      simp only [Option.bind_some,hr] at hx
      split at hx
      next hOk =>
        cases hx
        have ⟨heq,hInj⟩ := Bool.and_eq_true_iff.mp hOk
        exact ⟨Array.mem_iff_getElem.mpr ⟨offset,Array.getElem?_eq_some_iff.mp hr⟩,
          checked_packedTransform lo hi _ _ _ (of_decide_eq_true hInj) (beq_iff_eq.mp heq)⟩
      next => contradiction

def fastCoverSuffix (n depth : Nat) (index : Array (Nat × Nat))
    (rows : Array FamilyRow) (mask : Nat) : Bool :=
  (finishCensus n depth mask).all fun leaf =>
    (fastCoveringTransform (n:=n) leaf index rows).isSome

theorem fastCensus_cover {n depth : Nat} (lo : 3 ≤ n) (hi : n ≤ 8)
    (rows : List FamilyRow) (index : Array (Nat × Nat))
    (verified : (censusPrefixes n depth).all (fastCoverSuffix n depth index rows.toArray) = true)
    {p : Fin n → CTPoint} (hp : ctGeneral p) (hx : StrictMono (fun i => (p i).1)) :
    ∃ row ∈ rows, ∃ (f : Equiv.Perm (Fin n)) (mirror : Bool),
      Matches (orientMesh (p ∘ f) mirror) (orderedSign row.signs) := by
  obtain ⟨mask,hm,hBits⟩ := census_covers_coordinates hp hx
  have matchInput := orderedSign_matches hp hBits
  rw [census_partition n depth] at hm
  obtain ⟨headMask,hPrefix,hSuffix⟩ := List.mem_flatMap.mp hm
  have hPrefixCheck := List.all_eq_true.mp verified headMask hPrefix
  have present := List.all_eq_true.mp hPrefixCheck mask hSuffix
  cases hr : fastCoveringTransform (n:=n) mask index rows.toArray with
  | none => simp [hr] at present
  | some out =>
    obtain ⟨row,t⟩ := out
    obtain ⟨mem, matched⟩ := fastCoveringTransform_sound lo hi mask _ _ hr
    obtain ⟨f,hf⟩ := matchesTransform_sound lo hi hp matchInput t matched
    exact ⟨row, by simpa using mem, f, t.reflection, hf⟩

end PackedSignSearch

end CompatibleTriangulations
