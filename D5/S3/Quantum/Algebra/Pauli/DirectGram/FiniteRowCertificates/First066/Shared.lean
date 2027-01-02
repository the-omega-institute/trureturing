/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Shared
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite first066_columns consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Shared.first066_columns
   digest: Exact first066_columns prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.Common

/-! Source-only modular First066 proposal. Elaboration and kernel checking
have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data

/-- Reconstruct an optional signed location from its two scalar queries.
No equality decision procedure on SignedLocation is required. -/
theorem row_location_query_of_projections (q : Option SignedLocation)
    (i : Nat) (sg : Int)
    (hi : q.map SignedLocation.localIndex = some i)
    (hs : q.map SignedLocation.sign = some sg) : q = some ⟨i,sg⟩ := by
  cases q with
  | none => cases hi
  | some v =>
    cases v with
    | mk j t =>
      have hj : j = i := Option.some.inj hi
      have ht : t = sg := Option.some.inj hs
      cases hj
      cases ht
      rfl

/-- Keep the exact optional list lookup and total array default semantics;
decide only its Nat and Int projections at concrete applications. -/
theorem row_location_entry_of_projection_queries
    (xs : Array SignedLocation) (n i : Nat) (sg : Int)
    (hi : (xs.toList[n]?).map SignedLocation.localIndex = some i)
    (hs : (xs.toList[n]?).map SignedLocation.sign = some sg) :
    xs[n]! = ⟨i,sg⟩ := by
  apply row_array_entry_of_list_query
  exact row_location_query_of_projections _ i sg hi hs

def first066Pair (a : CoeffIndex) : Pair := ⟨(a,a), le_rfl⟩

def first066Columns : Array Nat :=
  #[0, 67, 133, 198, 262, 325, 387, 448, 508, 567, 625, 682, 738, 793,
    847, 900, 952, 1003, 1053, 1102, 1150, 1197, 1243, 1288, 1332, 1375, 1417, 1458,
    1498, 1537, 1575, 1612, 1648, 1683, 1717, 1750, 1782, 1813, 1843, 1872, 1900, 1927,
    1953, 1978, 2002, 2025, 2047, 2068, 2088, 2107, 2125, 2142, 2158, 2173, 2187, 2200,
    2212, 2223, 2233, 2242, 2250, 2257, 2263, 2268, 2272, 2275, 2277]

theorem first066_columns :
    directData.holoPairsByXor[directData.pairXor (first066Pair 66)]! = first066Columns := by
  decide +kernel

theorem first066_perms (a : CoeffIndex) :
    pairPerms (first066Pair a) = [(a,a)] := by
  simp [pairPerms, first066Pair]

theorem first066_holo_map :
    directData.holoMaps[0]!.representative = 0 := by
  decide +kernel

theorem first066_holo_dim :
    directData.holoGrams[0]!.dimension = 67 := by
  decide +kernel

theorem first066_holo_nums :
    integerGrams.holoNumerators[0]! = IntegerQuarticData.holo0 := by
  rfl

theorem first066_mixed_dim0 :
    directData.mixedGrams[0]!.dimension = 67 := by
  decide +kernel

theorem first066_mixed_nums0 :
    integerGrams.mixedNumerators[0]! = IntegerQuarticData.mixed0 := by
  rfl

theorem first066_mixed_dim1 :
    directData.mixedGrams[1]!.dimension = 40 := by
  decide +kernel

theorem first066_mixed_nums1 :
    integerGrams.mixedNumerators[1]! = IntegerQuarticData.mixed1 := by
  rfl

theorem first066_mixed_dim2 :
    directData.mixedGrams[2]!.dimension = 28 := by
  decide +kernel

theorem first066_mixed_nums2 :
    integerGrams.mixedNumerators[2]! = IntegerQuarticData.mixed2 := by
  rfl

theorem first066_mixed_dim3 :
    directData.mixedGrams[3]!.dimension = 18 := by
  decide +kernel

theorem first066_mixed_nums3 :
    integerGrams.mixedNumerators[3]! = IntegerQuarticData.mixed3 := by
  rfl

theorem first066_mixed_dim4 :
    directData.mixedGrams[4]!.dimension = 6 := by
  decide +kernel

theorem first066_mixed_nums4 :
    integerGrams.mixedNumerators[4]! = IntegerQuarticData.mixed4 := by
  rfl

theorem first066_mixed_map000 :
    directData.mixedMaps[0]!.representative = 0 := by
  decide +kernel

theorem first066_mixed_map001 :
    directData.mixedMaps[1]!.representative = 1 := by
  decide +kernel

theorem first066_mixed_map002 :
    directData.mixedMaps[2]!.representative = 1 := by
  decide +kernel

theorem first066_mixed_map003 :
    directData.mixedMaps[3]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map016 :
    directData.mixedMaps[16]!.representative = 1 := by
  decide +kernel

theorem first066_mixed_map017 :
    directData.mixedMaps[17]!.representative = 1 := by
  decide +kernel

theorem first066_mixed_map018 :
    directData.mixedMaps[18]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map019 :
    directData.mixedMaps[19]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map020 :
    directData.mixedMaps[20]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map022 :
    directData.mixedMaps[22]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map024 :
    directData.mixedMaps[24]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map026 :
    directData.mixedMaps[26]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map032 :
    directData.mixedMaps[32]!.representative = 1 := by
  decide +kernel

theorem first066_mixed_map033 :
    directData.mixedMaps[33]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map034 :
    directData.mixedMaps[34]!.representative = 1 := by
  decide +kernel

theorem first066_mixed_map035 :
    directData.mixedMaps[35]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map036 :
    directData.mixedMaps[36]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map037 :
    directData.mixedMaps[37]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map040 :
    directData.mixedMaps[40]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map041 :
    directData.mixedMaps[41]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map048 :
    directData.mixedMaps[48]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map049 :
    directData.mixedMaps[49]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map050 :
    directData.mixedMaps[50]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map051 :
    directData.mixedMaps[51]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map052 :
    directData.mixedMaps[52]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map053 :
    directData.mixedMaps[53]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map054 :
    directData.mixedMaps[54]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map056 :
    directData.mixedMaps[56]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map057 :
    directData.mixedMaps[57]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map058 :
    directData.mixedMaps[58]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map060 :
    directData.mixedMaps[60]!.representative = 4 := by
  decide +kernel

theorem first066_mixed_map080 :
    directData.mixedMaps[80]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map082 :
    directData.mixedMaps[82]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map084 :
    directData.mixedMaps[84]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map086 :
    directData.mixedMaps[86]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map096 :
    directData.mixedMaps[96]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map097 :
    directData.mixedMaps[97]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map100 :
    directData.mixedMaps[100]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map101 :
    directData.mixedMaps[101]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map112 :
    directData.mixedMaps[112]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map113 :
    directData.mixedMaps[113]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map114 :
    directData.mixedMaps[114]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map116 :
    directData.mixedMaps[116]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map117 :
    directData.mixedMaps[117]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map118 :
    directData.mixedMaps[118]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map120 :
    directData.mixedMaps[120]!.representative = 4 := by
  decide +kernel

theorem first066_mixed_map124 :
    directData.mixedMaps[124]!.representative = 4 := by
  decide +kernel

theorem first066_mixed_map144 :
    directData.mixedMaps[144]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map146 :
    directData.mixedMaps[146]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map152 :
    directData.mixedMaps[152]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map154 :
    directData.mixedMaps[154]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map160 :
    directData.mixedMaps[160]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map161 :
    directData.mixedMaps[161]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map168 :
    directData.mixedMaps[168]!.representative = 2 := by
  decide +kernel

theorem first066_mixed_map169 :
    directData.mixedMaps[169]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map176 :
    directData.mixedMaps[176]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map177 :
    directData.mixedMaps[177]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map178 :
    directData.mixedMaps[178]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map180 :
    directData.mixedMaps[180]!.representative = 4 := by
  decide +kernel

theorem first066_mixed_map184 :
    directData.mixedMaps[184]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map185 :
    directData.mixedMaps[185]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map186 :
    directData.mixedMaps[186]!.representative = 3 := by
  decide +kernel

theorem first066_mixed_map188 :
    directData.mixedMaps[188]!.representative = 4 := by
  decide +kernel

theorem first066_mixed_map240 :
    directData.mixedMaps[240]!.representative = 4 := by
  decide +kernel

theorem first066_mixed_map244 :
    directData.mixedMaps[244]!.representative = 4 := by
  decide +kernel

theorem first066_mixed_map248 :
    directData.mixedMaps[248]!.representative = 4 := by
  decide +kernel

theorem first066_mixed_map252 :
    directData.mixedMaps[252]!.representative = 4 := by
  decide +kernel

theorem first066_holo0_rows000_size :
    IntegerQuarticData.holo0Rows000.size = 2144 := by
  unfold IntegerQuarticData.holo0Rows000
  simp only [Array.size_append]
  decide +kernel

theorem first066_holo0_rows032_size :
    IntegerQuarticData.holo0Rows032.size = 2144 := by
  unfold IntegerQuarticData.holo0Rows032
  simp only [Array.size_append]
  decide +kernel

theorem first066_mixed0_rows000_size :
    IntegerQuarticData.mixed0Rows000.size = 2144 := by
  unfold IntegerQuarticData.mixed0Rows000
  simp only [Array.size_append]
  decide +kernel

theorem first066_mixed0_rows032_size :
    IntegerQuarticData.mixed0Rows032.size = 2144 := by
  unfold IntegerQuarticData.mixed0Rows032
  simp only [Array.size_append]
  decide +kernel

theorem first066_hxor066 :
    directData.pairXor (first066Pair 66) = 0 := by
  decide +kernel

theorem first066_hloc066 :
    directData.holoLocations[pairNumber (first066Pair 66)]! = ⟨66,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
