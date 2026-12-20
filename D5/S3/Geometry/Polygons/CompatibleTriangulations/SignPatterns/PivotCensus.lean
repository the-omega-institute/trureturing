/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PivotCensus
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Pivot census for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.ForcedBits
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PackedCensus
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.ProjectiveSigns

namespace CompatibleTriangulations

namespace PackedSignSearch

def pivotBit (n : Nat) [NeZero n] (i : Nat) : Bool :=
  match (signKeys n)[i]? with
  | none => false
  | some (a,_,_) => a == 0

def pivotCensus (n : Nat) [NeZero n] : List Nat :=
  fillWith (pivotBit n) (schedule n) 0 0

theorem pivotCensus_covers_valid {n : Nat} [NeZero n] {s : TripleCode n}
    (hs : validSignTable s)
    (hsPivot : ∀ b c, 0 < b → b < c → s 0 b c = true) :
    ∃ mask ∈ pivotCensus n, ∀ a b c, a < b → b < c →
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
  have hForced (i : Nat) (h : pivotBit n i = true) : lookup s i = true := by
    cases he : (signKeys n)[i]? with
    | none => simp [pivotBit,he] at h
    | some key =>
      obtain ⟨a,b,c⟩ := key
      have hKey := List.getElem?_eq_some_iff.mp he
      have hMem : (a,b,c) ∈ signKeys n :=
        List.mem_iff_getElem.mpr ⟨i,hKey⟩
      have habc : a < b ∧ b < c := by
        unfold signKeys at hMem
        obtain ⟨c',_,hc'⟩ := List.mem_flatMap.mp hMem
        obtain ⟨a',_,ha'⟩ := List.mem_flatMap.mp hc'
        obtain ⟨b',hB,hEq⟩ := List.mem_map.mp ha'
        cases hEq
        simpa only [Bool.and_eq_true,decide_eq_true_eq] using (List.mem_filter.mp hB).2
      have ha : a = 0 := by simpa [pivotBit,he] using h
      subst a
      simpa only [lookup,he] using hsPivot b c habc.1 habc.2
  obtain ⟨mask,hmask,hout⟩ := fillWith_complete (pivotBit n) (schedule n)
    (packedConditions n) (lookup s) hForced hChecks 0 0 hSchedule (by simp) (by simp)
  refine ⟨mask,hmask,fun a b c hab hbc => ?_⟩
  rw [hout, lookup_index s hab hbc]
  simpa [schedule] using bitIndex_lt hab hbc


theorem pivotCensus_covers_coordinates {n : Nat} {p : Fin (n+1) → CTPoint}
    (hp : ctGeneral p) (hx : StrictMono (fun i => (p i).1)) :
    ∃ e : Equiv.Perm (Fin (n+1)), ∃ mask ∈ pivotCensus (n+1),
      ∀ a b c, a < b → b < c →
        mask.testBit (bitIndex a b c) = coordinatesSignTable (p ∘ e) a b c := by
  obtain ⟨e,hs,forced⟩ := has_normalized_signotope hp hx
  obtain ⟨mask,hm,hbits⟩ := pivotCensus_covers_valid hs forced
  exact ⟨e,mask,hm,hbits⟩

end PackedSignSearch

end CompatibleTriangulations
