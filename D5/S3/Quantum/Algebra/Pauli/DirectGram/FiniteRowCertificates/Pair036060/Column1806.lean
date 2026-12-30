import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.Pair036060.Shared

/-! One source-only non-diagonal row pilot. No successful kernel build is claimed. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.Pair036060Data

private def columnPair1806 : Pair := ⟨(36,60), by decide⟩

private theorem decode1806 :
    directData.decodePair 1806 = some columnPair1806 := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1806]? = some (36,60)
  decide +kernel

private theorem perms1806 :
    pairPerms columnPair1806 = [(36,60),(60,36)] := by
  decide +kernel

private theorem hxor1806 :
    directData.pairXor columnPair1806 = 240 := by
  decide +kernel

private theorem hloc1806 :
    directData.holoLocations[pairNumber columnPair1806]! = ⟨2,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem hentry1806 :
    IntegerQuarticData.holo4[8]! = 227743969439625515116029465312 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem hnum1806 :
    integerGrams.Hnum directData pilotPair columnPair1806 = 227743969439625515116029465312 := by
  exact (row_hnum_of_queries integerGrams directData
    pilotPair columnPair1806 240 4 2 2 3 1 1 227743969439625515116029465312
    IntegerQuarticData.holo4 pilot_hxor hxor1806 pilot_hmap
    pilot_hloc hloc1806 pilot_hdim pilot_hnums hentry1806).trans
    (by decide +kernel)

private theorem mxor_left1806_0 :
    directData.orderedXor 36 36 = 0 := by
  decide +kernel

private theorem mxor_right1806_0 :
    directData.orderedXor 60 60 = 0 := by
  decide +kernel

private theorem mloc_left1806_0 :
    directData.mixedLocations[orderedPairNumber 36 36]! = ⟨36,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mloc_right1806_0 :
    directData.mixedLocations[orderedPairNumber 60 60]! = ⟨60,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mentry1806_0 :
    IntegerQuarticData.mixed0[2472]! = 13743890119765357551499506552 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.mixed0, Array.getElem?_append,
    Array.size_append, First066Data.first066_mixed0_rows000_size,
    First066Data.first066_mixed0_rows032_size]
  unfold IntegerQuarticData.mixed0Rows032
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem knum1806_0 :
    integerGrams.Knum directData 36 36 60 60 = 13743890119765357551499506552 := by
  exact (row_knum_of_queries integerGrams directData
    36 36 60 60 0 0 36 60 67
    1 1 13743890119765357551499506552 IntegerQuarticData.mixed0
    mxor_left1806_0 mxor_right1806_0 pilot_mmap000
    mloc_left1806_0 mloc_right1806_0 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 mentry1806_0).trans
    (by decide +kernel)

private theorem phase1806_0 :
    directData.phaseTrace4 36 36 60 60 = ⟨1,0⟩ := by
  decide +kernel

private theorem mxor_left1806_1 :
    directData.orderedXor 36 60 = 240 := by
  decide +kernel

private theorem mxor_right1806_1 :
    directData.orderedXor 36 60 = 240 := by
  decide +kernel

private theorem mloc_left1806_1 :
    directData.mixedLocations[orderedPairNumber 36 60]! = ⟨2,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mloc_right1806_1 :
    directData.mixedLocations[orderedPairNumber 36 60]! = ⟨2,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mentry1806_1 :
    IntegerQuarticData.mixed4[14]! = 15576839471164381290485760792 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem knum1806_1 :
    integerGrams.Knum directData 36 60 36 60 = 15576839471164381290485760792 := by
  exact (row_knum_of_queries integerGrams directData
    36 60 36 60 240 4 2 2 6
    1 1 15576839471164381290485760792 IntegerQuarticData.mixed4
    mxor_left1806_1 mxor_right1806_1 pilot_mmap240
    mloc_left1806_1 mloc_right1806_1 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 mentry1806_1).trans
    (by decide +kernel)

private theorem phase1806_1 :
    directData.phaseTrace4 36 60 60 36 = ⟨1,0⟩ := by
  decide +kernel

private theorem mxor_left1806_2 :
    directData.orderedXor 60 36 = 240 := by
  decide +kernel

private theorem mxor_right1806_2 :
    directData.orderedXor 60 36 = 240 := by
  decide +kernel

private theorem mloc_left1806_2 :
    directData.mixedLocations[orderedPairNumber 60 36]! = ⟨3,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mloc_right1806_2 :
    directData.mixedLocations[orderedPairNumber 60 36]! = ⟨3,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mentry1806_2 :
    IntegerQuarticData.mixed4[21]! = 15576839471164381290485760792 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem knum1806_2 :
    integerGrams.Knum directData 60 36 60 36 = 15576839471164381290485760792 := by
  exact (row_knum_of_queries integerGrams directData
    60 36 60 36 240 4 3 3 6
    1 1 15576839471164381290485760792 IntegerQuarticData.mixed4
    mxor_left1806_2 mxor_right1806_2 pilot_mmap240
    mloc_left1806_2 mloc_right1806_2 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 mentry1806_2).trans
    (by decide +kernel)

private theorem phase1806_2 :
    directData.phaseTrace4 60 36 36 60 = ⟨1,0⟩ := by
  decide +kernel

private theorem mxor_left1806_3 :
    directData.orderedXor 60 60 = 0 := by
  decide +kernel

private theorem mxor_right1806_3 :
    directData.orderedXor 36 36 = 0 := by
  decide +kernel

private theorem mloc_left1806_3 :
    directData.mixedLocations[orderedPairNumber 60 60]! = ⟨60,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mloc_right1806_3 :
    directData.mixedLocations[orderedPairNumber 36 36]! = ⟨36,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem mentry1806_3 :
    IntegerQuarticData.mixed0[4056]! = 13743890119765357551499506552 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.mixed0, Array.getElem?_append,
    Array.size_append, First066Data.first066_mixed0_rows000_size,
    First066Data.first066_mixed0_rows032_size]
  unfold IntegerQuarticData.mixed0Rows032
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem knum1806_3 :
    integerGrams.Knum directData 60 60 36 36 = 13743890119765357551499506552 := by
  exact (row_knum_of_queries integerGrams directData
    60 60 36 36 0 0 60 36 67
    1 1 13743890119765357551499506552 IntegerQuarticData.mixed0
    mxor_left1806_3 mxor_right1806_3 pilot_mmap000
    mloc_left1806_3 mloc_right1806_3 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 mentry1806_3).trans
    (by decide +kernel)

private theorem phase1806_3 :
    directData.phaseTrace4 60 60 36 36 = ⟨1,0⟩ := by
  decide +kernel

private theorem norm1806 :
    normNumerator pilotPair columnPair1806 = 16 := by
  have he : pilotPair = columnPair1806 := by rfl
  rw [← he]
  exact row_norm_self_of_multiplicity pilotPair 2 pilot_multiplicity

theorem pilot_column1806 :
    rowColumnCheck integerGrams directData pilotPair 1806 = true := by
  apply row_decoded_column integerGrams directData pilotPair columnPair1806
    1806 decode1806
  exact row_coefficient_two_two_of_queries integerGrams directData pilotPair columnPair1806
    36 60 36 60 23865452385123749400000000000 16 227743969439625515116029465312
    13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
    ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩ ⟨1,0⟩
    pilot_perms perms1806 (by rfl) norm1806 hnum1806
    knum1806_0 knum1806_1 knum1806_2 knum1806_3
    phase1806_0 phase1806_1 phase1806_2 phase1806_3
    (by decide +kernel) (by decide +kernel)

theorem pilot_coverage :
    checkPairCoverage directData pilotPair = true := by
  apply row_coverage_of_columns directData pilotPair pilotColumns pilot_columns
    ⟨2, by decide⟩
  exact decode1806

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.Pair036060Data
