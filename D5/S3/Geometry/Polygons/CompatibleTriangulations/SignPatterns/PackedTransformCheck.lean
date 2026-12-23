/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PackedTransformCheck
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Packed transform check for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.OrbitCandidates

namespace CompatibleTriangulations

namespace PackedSignSearch

private theorem fold_exists {K : Type} (items : List K) (key : K → Nat) (use : K → Bool)
    (mask i : Nat) :
    (((items.foldl (fun m k => if use k then m ||| 2^(key k) else m) mask).testBit i) = true) ↔
      mask.testBit i = true ∨ ∃ k ∈ items, use k = true ∧ key k = i := by
  induction items generalizing mask with
  | nil => simp
  | cons item rest ih =>
      rw [List.foldl_cons, ih]
      by_cases h : use item = true
      · simp only [h, ite_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
          decide_eq_true_eq, List.mem_cons]
        constructor
        · rintro ((hMask | hKey) | ⟨k,hMem,hUse,hIndex⟩)
          · exact Or.inl hMask
          · exact Or.inr ⟨item,Or.inl rfl,h,hKey⟩
          · exact Or.inr ⟨k,Or.inr hMem,hUse,hIndex⟩
        · rintro (hMask | ⟨k,hMem,hUse,hIndex⟩)
          · exact Or.inl (Or.inl hMask)
          · rcases hMem with rfl | hm
            · exact Or.inl (Or.inr hIndex)
            · exact Or.inr ⟨k,hm,hUse,hIndex⟩
      · simp only [h, List.mem_cons]
        constructor
        · rintro (hMask | ⟨k,hMem,hUse,hIndex⟩)
          · exact Or.inl hMask
          · exact Or.inr ⟨k,Or.inr hMem,hUse,hIndex⟩
        · rintro (hMask | ⟨k,hMem,hUse,hIndex⟩)
          · exact Or.inl hMask
          · rcases hMem with rfl | hm
            · exact (h hUse).elim
            · exact Or.inr ⟨k,hm,hUse,hIndex⟩

private theorem signKey_characterize {n : Nat} {a b c : Fin n} :
    (a,b,c) ∈ signKeys n ↔ a < b ∧ b < c := by
  unfold signKeys
  constructor
  · intro h
    obtain ⟨c',_,hc'⟩ := List.mem_flatMap.mp h
    obtain ⟨a',_,ha'⟩ := List.mem_flatMap.mp hc'
    obtain ⟨b',hb',he⟩ := List.mem_map.mp ha'
    cases he
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using (List.mem_filter.mp hb').2
  · rintro ⟨hab,hbc⟩
    exact List.mem_flatMap.mpr ⟨c, by simp, List.mem_flatMap.mpr
      ⟨a, by simp, List.mem_map.mpr ⟨b, by simp [hab,hbc],rfl⟩⟩⟩

theorem packTransformed_bit {n : Nat} (lo : 3 ≤ n) (hi : n ≤ 8) (mask : Nat)
    (t : Transform n) {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    (packTransformed mask t).testBit (fastIndex a b c) =
      (signsAt mask (t.labels a) (t.labels b) (t.labels c) != t.reflection) := by
  let code (k : SignKey n) := fastIndex k.1 k.2.1 k.2.2
  let bit (k : SignKey n) :=
    signsAt mask (t.labels k.1) (t.labels k.2.1) (t.labels k.2.2) != t.reflection
  apply Bool.eq_iff_iff.mpr
  change _ ↔ bit (a,b,c) = true
  have h := fold_exists (signKeys n) code bit 0 (fastIndex a b c)
  change (packTransformed mask t).testBit (fastIndex a b c) = true ↔ _ at h
  rw [h]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨⟨i,j,k⟩,hMem,hUse,hIndex⟩
    obtain ⟨hij,hjk⟩ := signKey_characterize.mp hMem
    have hi' : bitIndex i j k = bitIndex a b c := by
      simpa only [code, fastIndex_eq lo hi i j k hij hjk,
        fastIndex_eq lo hi a b c hab hbc] using hIndex
    have eq := List.idxOf_inj hMem |>.mp hi'
    rwa [eq] at hUse
  · intro hUse
    exact ⟨(a,b,c),signKey_characterize.mpr ⟨hab,hbc⟩,hUse,rfl⟩

theorem checked_packedTransform {n : Nat} (lo : 3 ≤ n) (hi : n ≤ 8)
    (mask expected : Nat) (t : Transform n)
    (hInjective : Function.Injective t.labels)
    (hPacked : packTransformed mask t = expected) :
    matchesTransform mask expected t = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true hInjective,decide_eq_true ?_⟩
  intro a b c hab hbc
  rw [← hPacked]
  exact (packTransformed_bit lo hi mask t hab hbc).symm

end PackedSignSearch

end CompatibleTriangulations
