import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.Pair036060.Shared

/-! One source-only non-diagonal row pilot. No successful kernel build is claimed. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.Pair036060Data

private def columnPair1713 : Pair := ⟨(33,63), by decide⟩

private theorem decode1713 :
    directData.decodePair 1713 = some columnPair1713 := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1713]? = some (33,63)
  decide +kernel

private theorem perms1713 :
    pairPerms columnPair1713 = [(33,63),(63,33)] := by
  decide +kernel

private theorem hxor1713 :
    directData.pairXor columnPair1713 = 240 := by
  decide +kernel

private theorem hloc1713 :
    directData.holoLocations[pairNumber columnPair1713]! = ⟨1,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem hentry1713 :
    IntegerQuarticData.holo4[7]! = (-111097954726646337024099216120) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem hnum1713 :
    integerGrams.Hnum directData pilotPair columnPair1713 = (-111097954726646337024099216120) := by
  exact (row_hnum_of_queries integerGrams directData
    pilotPair columnPair1713 240 4 2 1 3 1 1 (-111097954726646337024099216120)
    IntegerQuarticData.holo4 pilot_hxor hxor1713 pilot_hmap
    pilot_hloc hloc1713 pilot_hdim pilot_hnums hentry1713).trans
    (by decide +kernel)

private theorem mxor_left1713_0 :
    directData.orderedXor 36 33 = 192 := by
  decide +kernel

private theorem mxor_right1713_0 :
    directData.orderedXor 63 60 = 192 := by
  decide +kernel

private theorem mloc_left1713_0 :
    directData.mixedLocations[orderedPairNumber 36 33]! = ⟨13,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mloc_right1713_0 :
    directData.mixedLocations[orderedPairNumber 63 60]! = ⟨16,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mentry1713_0 :
    IntegerQuarticData.mixed2[380]! = 3909036296537834856024804030 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem knum1713_0 :
    integerGrams.Knum directData 36 33 63 60 = 3909036296537834856024804030 := by
  exact (row_knum_of_queries integerGrams directData
    36 33 63 60 192 2 13 16 28
    1 1 3909036296537834856024804030 IntegerQuarticData.mixed2
    mxor_left1713_0 mxor_right1713_0 pilot_mmap192
    mloc_left1713_0 mloc_right1713_0 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 mentry1713_0).trans
    (by decide +kernel)

private theorem phase1713_0 :
    directData.phaseTrace4 36 33 60 63 = ⟨1,0⟩ := by
  decide +kernel

private theorem mxor_left1713_1 :
    directData.orderedXor 36 63 = 48 := by
  decide +kernel

private theorem mxor_right1713_1 :
    directData.orderedXor 33 60 = 48 := by
  decide +kernel

private theorem mloc_left1713_1 :
    directData.mixedLocations[orderedPairNumber 36 63]! = ⟨7,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mloc_right1713_1 :
    directData.mixedLocations[orderedPairNumber 33 60]! = ⟨4,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mentry1713_1 :
    IntegerQuarticData.mixed2[200]! = 3909036296537834856024804030 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem knum1713_1 :
    integerGrams.Knum directData 36 63 33 60 = 3909036296537834856024804030 := by
  exact (row_knum_of_queries integerGrams directData
    36 63 33 60 48 2 7 4 28
    1 1 3909036296537834856024804030 IntegerQuarticData.mixed2
    mxor_left1713_1 mxor_right1713_1 pilot_mmap048
    mloc_left1713_1 mloc_right1713_1 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 mentry1713_1).trans
    (by decide +kernel)

private theorem phase1713_1 :
    directData.phaseTrace4 36 63 60 33 = ⟨1,0⟩ := by
  decide +kernel

private theorem mxor_left1713_2 :
    directData.orderedXor 60 33 = 48 := by
  decide +kernel

private theorem mxor_right1713_2 :
    directData.orderedXor 63 36 = 48 := by
  decide +kernel

private theorem mloc_left1713_2 :
    directData.mixedLocations[orderedPairNumber 60 33]! = ⟨13,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mloc_right1713_2 :
    directData.mixedLocations[orderedPairNumber 63 36]! = ⟨16,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mentry1713_2 :
    IntegerQuarticData.mixed2[380]! = 3909036296537834856024804030 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem knum1713_2 :
    integerGrams.Knum directData 60 33 63 36 = 3909036296537834856024804030 := by
  exact (row_knum_of_queries integerGrams directData
    60 33 63 36 48 2 13 16 28
    1 1 3909036296537834856024804030 IntegerQuarticData.mixed2
    mxor_left1713_2 mxor_right1713_2 pilot_mmap048
    mloc_left1713_2 mloc_right1713_2 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 mentry1713_2).trans
    (by decide +kernel)

private theorem phase1713_2 :
    directData.phaseTrace4 60 33 36 63 = ⟨1,0⟩ := by
  decide +kernel

private theorem mxor_left1713_3 :
    directData.orderedXor 60 63 = 192 := by
  decide +kernel

private theorem mxor_right1713_3 :
    directData.orderedXor 33 36 = 192 := by
  decide +kernel

private theorem mloc_left1713_3 :
    directData.mixedLocations[orderedPairNumber 60 63]! = ⟨7,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mloc_right1713_3 :
    directData.mixedLocations[orderedPairNumber 33 36]! = ⟨4,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mentry1713_3 :
    IntegerQuarticData.mixed2[200]! = 3909036296537834856024804030 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem knum1713_3 :
    integerGrams.Knum directData 60 63 33 36 = 3909036296537834856024804030 := by
  exact (row_knum_of_queries integerGrams directData
    60 63 33 36 192 2 7 4 28
    1 1 3909036296537834856024804030 IntegerQuarticData.mixed2
    mxor_left1713_3 mxor_right1713_3 pilot_mmap192
    mloc_left1713_3 mloc_right1713_3 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 mentry1713_3).trans
    (by decide +kernel)

private theorem phase1713_3 :
    directData.phaseTrace4 60 63 36 33 = ⟨1,0⟩ := by
  decide +kernel

private theorem norm1713 :
    normNumerator pilotPair columnPair1713 = 0 := by
  apply row_norm_of_distinct
  decide +kernel

theorem pilot_column1713 :
    rowColumnCheck integerGrams directData pilotPair 1713 = true := by
  apply row_decoded_column integerGrams directData pilotPair columnPair1713
    1713 decode1713
  exact row_coefficient_two_two_of_queries integerGrams directData pilotPair columnPair1713
    36 60 33 63 23865452385123749400000000000 0 (-111097954726646337024099216120)
    3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
    ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩
    pilot_perms perms1713 (by rfl) norm1713 hnum1713
    knum1713_0 knum1713_1 knum1713_2 knum1713_3
    phase1713_0 phase1713_1 phase1713_2 phase1713_3
    (by decide +kernel) (by decide +kernel)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.Pair036060Data
