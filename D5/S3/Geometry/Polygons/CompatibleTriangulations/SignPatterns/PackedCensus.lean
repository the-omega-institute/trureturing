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

def census (n : Nat) : List Nat := fill (schedule n) 0 0

def lookup {n : Nat} (s : TripleCode n) (i : Nat) : Bool :=
  match (signKeys n)[i]? with
  | some (a,b,c) => s a b c
  | none => false

theorem lookup_index {n : Nat} (s : TripleCode n) {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    lookup s (bitIndex a b c) = s a b c := by
  have hb := bitIndex_lt hab hbc
  unfold lookup bitIndex at *
  rw [List.getElem?_eq_getElem hb, List.getElem_idxOf]

theorem census_covers_valid {n : Nat} {s : TripleCode n} (hs : validSignTable s) :
    ∃ mask ∈ census n, ∀ a b c, a < b → b < c →
      mask.testBit (bitIndex a b c) = s a b c := by
  have hChecks (q : Constraint) (hq : q ∈ packedConditions n) :
      oneSignChange (lookup s q.1) (lookup s q.2.1) (lookup s q.2.2.1)
        (lookup s q.2.2.2) = true := by
    unfold packedConditions at hq
    rcases List.mem_flatMap.mp hq with ⟨a,_, ha⟩
    rcases List.mem_flatMap.mp ha with ⟨b,_, hb⟩
    rcases List.mem_flatMap.mp hb with ⟨c,_, hc⟩
    rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
    have h : (a < b ∧ b < c) ∧ c < d := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using (List.mem_filter.mp hd).2
    obtain ⟨⟨hab,hbc⟩,hcd⟩ := h
    simp only [lookup_index s hab hbc, lookup_index s hab (hbc.trans hcd),
      lookup_index s (hab.trans hbc) hcd, lookup_index s hbc hcd]
    exact hs a b c d hab hbc hcd
  have hSchedule (j : Nat) (hj : j < (schedule n).length)
      (q : Constraint) (hq : q ∈ (schedule n)[j]'hj) :
      q ∈ packedConditions n ∧ completeAt (0+j) q = true := by
    have hAt : (schedule n)[j]'hj = (packedConditions n).filter (completeAt j) := by
      unfold schedule at hj ⊢
      rw [List.getElem_map, List.getElem_range]
    rw [hAt] at hq
    simpa only [Nat.zero_add] using List.mem_filter.mp hq
  obtain ⟨mask,hmask,hout⟩ := fill_complete (schedule n) (packedConditions n)
    (lookup s) hChecks 0 0 hSchedule (by simp) (by simp)
  refine ⟨mask,hmask,fun a b c hab hbc => ?_⟩
  rw [hout, lookup_index s hab hbc]
  simpa [schedule] using bitIndex_lt hab hbc

theorem census_covers_coordinates {n : Nat} {p : Fin n → CTPoint}
    (hp : ctGeneral p) (hx : StrictMono (fun i => (p i).1)) :
    ∃ mask ∈ census n, ∀ a b c, a < b → b < c →
      mask.testBit (bitIndex a b c) = coordinatesSignTable p a b c :=
  census_covers_valid (coordinatesSignTable_valid hp hx)

end PackedSignSearch

end CompatibleTriangulations
