/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/OrbitCoverage
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Orbit coverage for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.OrbitCandidates

namespace CompatibleTriangulations

open FiniteMeshChecks

namespace PackedSignSearch

def rowIndex (rows : List FamilyRow) : Array (Nat × Nat) :=
  (sortForKernel (fun x y : Nat × Nat => x.1 ≤ y.1)
    (rows.zipIdx.map (fun (r,i) => (r.signs,i)))).toArray

private def findRowIndex (index : Array (Nat × Nat)) (key : Nat) :
    Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, first, stop =>
    if first < stop then
      let middle := (first + stop) / 2
      match index[middle]? with
      | none => none
      | some entry =>
        if entry.1 == key then some entry
        else if entry.1 < key then findRowIndex index key fuel (middle+1) stop
        else findRowIndex index key fuel first middle
    else none

def coveringTransform {n : Nat} (mask : Nat)
    (index : Array (Nat × Nat)) (rows : Array FamilyRow) : Option (FamilyRow × Transform n) :=
  (canonicalCandidates (n:=n) mask).findSome? fun t => do
    let key := packTransformed mask t
    let (_, i) ← findRowIndex index key (Nat.log2 index.size + 2) 0 index.size
    let row ← rows[i]?
    if matchesTransform mask row.signs t then some (row,t) else none

private theorem coveringTransform_sound {n : Nat} (mask : Nat)
    (index : Array (Nat × Nat)) (rows : Array FamilyRow)
    {row : FamilyRow} {t : Transform n}
    (h : coveringTransform mask index rows = some (row,t)) :
    row ∈ rows ∧ matchesTransform mask row.signs t = true := by
  unfold coveringTransform at h
  obtain ⟨_,x,_,_,hx,_⟩ := List.findSome?_eq_some_iff.mp h
  simp only [Option.bind_eq_bind] at hx
  generalize hIndex : findRowIndex index (packTransformed mask x) (Nat.log2 index.size + 2) 0 index.size = choice at hx
  cases choice with
  | none => contradiction
  | some pair =>
    obtain ⟨key,j⟩ := pair
    change (rows[j]?).bind _ = some (row,t) at hx
    cases hr : rows[j]? with
    | none => simp [hr] at hx
    | some found =>
      simp only [hr,Option.bind_some] at hx
      split at hx
      next hOk =>
        cases hx
        exact ⟨Array.mem_iff_getElem.mpr ⟨j,Array.getElem?_eq_some_iff.mp hr⟩,hOk⟩
      next => contradiction

def coverCensus (n : Nat) (rows : List FamilyRow) : Bool :=
  let index := rowIndex rows
  let data := rows.toArray
  (census n).all (fun mask => (coveringTransform (n:=n) mask index data).isSome)

theorem coverCensus_sound {n : Nat} (hn : 3 ≤ n) (h8 : n ≤ 8)
    (rows : List FamilyRow) (hCover : coverCensus n rows = true)
    {p : Fin n → CTPoint} (hp : ctGeneral p) (hx : StrictMono (fun i => (p i).1)) :
    ∃ row ∈ rows, ∃ (f : Equiv.Perm (Fin n)) (mirror : Bool),
      Matches (orientMesh (p ∘ f) mirror) (orderedSign row.signs) := by
  obtain ⟨mask,hm,hBits⟩ := census_covers_coordinates hp hx
  have matchInput := orderedSign_matches hp hBits
  have present := List.all_eq_true.mp hCover mask hm
  cases hr : coveringTransform (n:=n) mask (rowIndex rows) rows.toArray with
  | none => simp [hr] at present
  | some out =>
    obtain ⟨row,t⟩ := out
    obtain ⟨mem, matched⟩ := coveringTransform_sound mask _ _ hr
    obtain ⟨f,hf⟩ := matchesTransform_sound hn h8 hp matchInput t matched
    exact ⟨row, by simpa using mem, f, t.reflection, hf⟩

end PackedSignSearch

end CompatibleTriangulations
