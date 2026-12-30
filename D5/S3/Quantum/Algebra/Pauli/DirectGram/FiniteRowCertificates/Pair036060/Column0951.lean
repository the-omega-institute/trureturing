import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.Pair036060.Shared

/-! One source-only non-diagonal row pilot. No successful kernel build is claimed. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.Pair036060Data

private def columnPair0951 : Pair := ⟨(15,66), by decide⟩

private theorem decode0951 :
    directData.decodePair 951 = some columnPair0951 := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[951]? = some (15,66)
  decide +kernel

private theorem perms0951 :
    pairPerms columnPair0951 = [(15,66),(66,15)] := by
  decide +kernel

private theorem hxor0951 :
    directData.pairXor columnPair0951 = 240 := by
  decide +kernel

private theorem hloc0951 :
    directData.holoLocations[pairNumber columnPair0951]! = ⟨0,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem hentry0951 :
    IntegerQuarticData.holo4[6]! = (-111097954726646337024099216120) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem hnum0951 :
    integerGrams.Hnum directData pilotPair columnPair0951 = (-111097954726646337024099216120) := by
  exact (row_hnum_of_queries integerGrams directData
    pilotPair columnPair0951 240 4 2 0 3 1 1 (-111097954726646337024099216120)
    IntegerQuarticData.holo4 pilot_hxor hxor0951 pilot_hmap
    pilot_hloc hloc0951 pilot_hdim pilot_hnums hentry0951).trans
    (by decide +kernel)

private theorem mxor_left0951_0 :
    directData.orderedXor 36 15 = 160 := by
  decide +kernel

private theorem mxor_right0951_0 :
    directData.orderedXor 66 60 = 160 := by
  decide +kernel

private theorem mloc_left0951_0 :
    directData.mixedLocations[orderedPairNumber 36 15]! = ⟨13,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mloc_right0951_0 :
    directData.mixedLocations[orderedPairNumber 66 60]! = ⟨16,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mentry0951_0 :
    IntegerQuarticData.mixed2[380]! = 3909036296537834856024804030 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem knum0951_0 :
    integerGrams.Knum directData 36 15 66 60 = 3909036296537834856024804030 := by
  exact (row_knum_of_queries integerGrams directData
    36 15 66 60 160 2 13 16 28
    1 1 3909036296537834856024804030 IntegerQuarticData.mixed2
    mxor_left0951_0 mxor_right0951_0 pilot_mmap160
    mloc_left0951_0 mloc_right0951_0 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 mentry0951_0).trans
    (by decide +kernel)

private theorem phase0951_0 :
    directData.phaseTrace4 36 15 60 66 = ⟨1,0⟩ := by
  decide +kernel

private theorem mxor_left0951_1 :
    directData.orderedXor 36 66 = 80 := by
  decide +kernel

private theorem mxor_right0951_1 :
    directData.orderedXor 15 60 = 80 := by
  decide +kernel

private theorem mloc_left0951_1 :
    directData.mixedLocations[orderedPairNumber 36 66]! = ⟨7,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mloc_right0951_1 :
    directData.mixedLocations[orderedPairNumber 15 60]! = ⟨4,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mentry0951_1 :
    IntegerQuarticData.mixed2[200]! = 3909036296537834856024804030 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem knum0951_1 :
    integerGrams.Knum directData 36 66 15 60 = 3909036296537834856024804030 := by
  exact (row_knum_of_queries integerGrams directData
    36 66 15 60 80 2 7 4 28
    1 1 3909036296537834856024804030 IntegerQuarticData.mixed2
    mxor_left0951_1 mxor_right0951_1 pilot_mmap080
    mloc_left0951_1 mloc_right0951_1 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 mentry0951_1).trans
    (by decide +kernel)

private theorem phase0951_1 :
    directData.phaseTrace4 36 66 60 15 = ⟨1,0⟩ := by
  decide +kernel

private theorem mxor_left0951_2 :
    directData.orderedXor 60 15 = 80 := by
  decide +kernel

private theorem mxor_right0951_2 :
    directData.orderedXor 66 36 = 80 := by
  decide +kernel

private theorem mloc_left0951_2 :
    directData.mixedLocations[orderedPairNumber 60 15]! = ⟨13,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mloc_right0951_2 :
    directData.mixedLocations[orderedPairNumber 66 36]! = ⟨16,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mentry0951_2 :
    IntegerQuarticData.mixed2[380]! = 3909036296537834856024804030 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem knum0951_2 :
    integerGrams.Knum directData 60 15 66 36 = 3909036296537834856024804030 := by
  exact (row_knum_of_queries integerGrams directData
    60 15 66 36 80 2 13 16 28
    1 1 3909036296537834856024804030 IntegerQuarticData.mixed2
    mxor_left0951_2 mxor_right0951_2 pilot_mmap080
    mloc_left0951_2 mloc_right0951_2 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 mentry0951_2).trans
    (by decide +kernel)

private theorem phase0951_2 :
    directData.phaseTrace4 60 15 36 66 = ⟨1,0⟩ := by
  decide +kernel

private theorem mxor_left0951_3 :
    directData.orderedXor 60 66 = 160 := by
  decide +kernel

private theorem mxor_right0951_3 :
    directData.orderedXor 15 36 = 160 := by
  decide +kernel

private theorem mloc_left0951_3 :
    directData.mixedLocations[orderedPairNumber 60 66]! = ⟨7,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mloc_right0951_3 :
    directData.mixedLocations[orderedPairNumber 15 36]! = ⟨4,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mentry0951_3 :
    IntegerQuarticData.mixed2[200]! = 3909036296537834856024804030 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem knum0951_3 :
    integerGrams.Knum directData 60 66 15 36 = 3909036296537834856024804030 := by
  exact (row_knum_of_queries integerGrams directData
    60 66 15 36 160 2 7 4 28
    1 1 3909036296537834856024804030 IntegerQuarticData.mixed2
    mxor_left0951_3 mxor_right0951_3 pilot_mmap160
    mloc_left0951_3 mloc_right0951_3 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 mentry0951_3).trans
    (by decide +kernel)

private theorem phase0951_3 :
    directData.phaseTrace4 60 66 36 15 = ⟨1,0⟩ := by
  decide +kernel

private theorem norm0951 :
    normNumerator pilotPair columnPair0951 = 0 := by
  apply row_norm_of_distinct
  decide +kernel

theorem pilot_column0951 :
    rowColumnCheck integerGrams directData pilotPair 951 = true := by
  apply row_decoded_column integerGrams directData pilotPair columnPair0951
    951 decode0951
  exact row_coefficient_two_two_of_queries integerGrams directData pilotPair columnPair0951
    36 60 15 66 23865452385123749400000000000 0 (-111097954726646337024099216120)
    3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
    ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩
    pilot_perms perms0951 (by rfl) norm0951 hnum0951
    knum0951_0 knum0951_1 knum0951_2 knum0951_3
    phase0951_0 phase0951_1 phase0951_2 phase0951_3
    (by decide +kernel) (by decide +kernel)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.Pair036060Data
