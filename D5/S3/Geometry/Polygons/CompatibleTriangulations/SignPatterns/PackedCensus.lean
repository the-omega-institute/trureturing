/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PackedCensus
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Packed census for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PackedSearch

namespace CompatibleTriangulations

namespace PackedSignSearch

def bitIndex {n : Nat} (a b c : Fin n) : Nat := (signKeys n).idxOf (a,b,c)

private theorem key_mem {n : Nat} {a b c : Fin n}
    (hab : a < b) (hbc : b < c) : (a,b,c) ∈ signKeys n := by
  unfold signKeys
  refine List.mem_flatMap.mpr ⟨c, by simp, List.mem_flatMap.mpr ⟨a, by simp, ?_⟩⟩
  exact List.mem_map.mpr ⟨b, by simp [hab,hbc], rfl⟩

theorem bitIndex_lt {n : Nat} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    bitIndex a b c < (signKeys n).length := List.idxOf_lt_length_iff.mpr (key_mem hab hbc)

def packedConditions (n : Nat) : List Constraint :=
  (List.finRange n).flatMap fun a =>
    (List.finRange n).flatMap fun b =>
      (List.finRange n).flatMap fun c =>
        ((List.finRange n).filter (fun d => a < b && b < c && c < d)).map fun d =>
          (bitIndex a b c,bitIndex a b d,bitIndex a c d,bitIndex b c d)

def schedule (n : Nat) : List (List Constraint) :=
  (List.range (signKeys n).length).map fun i => (packedConditions n).filter (completeAt i)

def lookup {n : Nat} (s : TripleCode n) (i : Nat) : Bool :=
  match (signKeys n)[i]? with
  | some (a,b,c) => s a b c
  | none => false

theorem lookup_index {n : Nat} (s : TripleCode n) {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    lookup s (bitIndex a b c) = s a b c := by
  have hb := bitIndex_lt hab hbc
  unfold lookup bitIndex at *
  rw [List.getElem?_eq_getElem hb, List.getElem_idxOf]

end PackedSignSearch

end CompatibleTriangulations
