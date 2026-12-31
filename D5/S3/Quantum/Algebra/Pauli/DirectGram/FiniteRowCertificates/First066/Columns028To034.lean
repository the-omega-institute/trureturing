/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns028To034
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite first066_column028 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns028To034.first066_column028
   digest: Exact first066_column028 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Source-only modular First066 proposal. Elaboration and kernel checking
have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
private theorem first066_decode028 :
    directData.decodePair 1498 = some (first066Pair 28) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1498]? = some (28,28)
  decide +kernel

private theorem first066_hxor028 :
    directData.pairXor (first066Pair 28) = 0 := by
  decide +kernel

private theorem first066_hloc028 :
    directData.holoLocations[pairNumber (first066Pair 28)]! = ⟨28,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry028 :
    IntegerQuarticData.holo0[4450]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left028 :
    directData.orderedXor 66 28 = 86 := by
  decide +kernel

private theorem first066_mxor_right028 :
    directData.orderedXor 28 66 = 86 := by
  decide +kernel

private theorem first066_mloc_left028 :
    directData.mixedLocations[orderedPairNumber 66 28]! = ⟨13,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right028 :
    directData.mixedLocations[orderedPairNumber 28 66]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry028 :
    IntegerQuarticData.mixed3[239]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum028 :
    integerGrams.Knum directData 66 28 28 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 28 28 66 86 3 13 5 18 1 1 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left028 first066_mxor_right028
    first066_mixed_map086 first066_mloc_left028 first066_mloc_right028
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry028).trans
    (by decide +kernel)

private theorem first066_norm028 :
    normNumerator (first066Pair 66) (first066Pair 28) = 0 := by
  decide +kernel

private theorem first066_real028 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 28)).re = (-1) := by
  decide +kernel

private theorem first066_imag028 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 28)).im = 0 := by
  decide +kernel

private theorem first066_hnum028 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 28) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 28) 0 0 66 28 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor028 first066_holo_map first066_hloc066 first066_hloc028
    first066_holo_dim first066_holo_nums first066_hentry028).trans
    (by decide +kernel)

theorem first066_column028 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1498 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 28)
    1498 first066_decode028
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 28)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm028 first066_real028 first066_imag028
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 28)
      66 66 28 28 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 28) first066_hnum028 first066_knum028)
    (by decide +kernel)

private theorem first066_decode029 :
    directData.decodePair 1537 = some (first066Pair 29) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1537]? = some (29,29)
  decide +kernel

private theorem first066_hxor029 :
    directData.pairXor (first066Pair 29) = 0 := by
  decide +kernel

private theorem first066_hloc029 :
    directData.holoLocations[pairNumber (first066Pair 29)]! = ⟨29,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry029 :
    IntegerQuarticData.holo0[4451]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left029 :
    directData.orderedXor 66 29 = 82 := by
  decide +kernel

private theorem first066_mxor_right029 :
    directData.orderedXor 29 66 = 82 := by
  decide +kernel

private theorem first066_mloc_left029 :
    directData.mixedLocations[orderedPairNumber 66 29]! = ⟨13,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right029 :
    directData.mixedLocations[orderedPairNumber 29 66]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry029 :
    IntegerQuarticData.mixed3[239]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum029 :
    integerGrams.Knum directData 66 29 29 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 29 29 66 82 3 13 5 18 1 1 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left029 first066_mxor_right029
    first066_mixed_map082 first066_mloc_left029 first066_mloc_right029
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry029).trans
    (by decide +kernel)

private theorem first066_norm029 :
    normNumerator (first066Pair 66) (first066Pair 29) = 0 := by
  decide +kernel

private theorem first066_real029 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 29)).re = (-1) := by
  decide +kernel

private theorem first066_imag029 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 29)).im = 0 := by
  decide +kernel

private theorem first066_hnum029 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 29) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 29) 0 0 66 29 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor029 first066_holo_map first066_hloc066 first066_hloc029
    first066_holo_dim first066_holo_nums first066_hentry029).trans
    (by decide +kernel)

theorem first066_column029 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1537 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 29)
    1537 first066_decode029
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 29)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm029 first066_real029 first066_imag029
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 29)
      66 66 29 29 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 29) first066_hnum029 first066_knum029)
    (by decide +kernel)

private theorem first066_decode030 :
    directData.decodePair 1575 = some (first066Pair 30) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1575]? = some (30,30)
  decide +kernel

private theorem first066_hxor030 :
    directData.pairXor (first066Pair 30) = 0 := by
  decide +kernel

private theorem first066_hloc030 :
    directData.holoLocations[pairNumber (first066Pair 30)]! = ⟨30,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry030 :
    IntegerQuarticData.holo0[4452]! = (-16854584232044305223091208440) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left030 :
    directData.orderedXor 66 30 = 16 := by
  decide +kernel

private theorem first066_mxor_right030 :
    directData.orderedXor 30 66 = 16 := by
  decide +kernel

private theorem first066_mloc_left030 :
    directData.mixedLocations[orderedPairNumber 66 30]! = ⟨19,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right030 :
    directData.mixedLocations[orderedPairNumber 30 66]! = ⟨9,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry030 :
    IntegerQuarticData.mixed1[769]! = (-7010868153079444176908791560) := by
  apply row_array_entry_of_query
  unfold IntegerQuarticData.mixed1
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_knum030 :
    integerGrams.Knum directData 66 30 30 66 = (-7010868153079444176908791560) := by
  exact (row_knum_of_queries integerGrams directData
    66 30 30 66 16 1 19 9 40 1 1 (-7010868153079444176908791560)
    IntegerQuarticData.mixed1 first066_mxor_left030 first066_mxor_right030
    first066_mixed_map016 first066_mloc_left030 first066_mloc_right030
    first066_mixed_dim1 first066_mixed_nums1 first066_mentry030).trans
    (by decide +kernel)

private theorem first066_norm030 :
    normNumerator (first066Pair 66) (first066Pair 30) = 0 := by
  decide +kernel

private theorem first066_real030 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 30)).re = 1 := by
  decide +kernel

private theorem first066_imag030 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 30)).im = 0 := by
  decide +kernel

private theorem first066_hnum030 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 30) = (-16854584232044305223091208440) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 30) 0 0 66 30 67 1 1 (-16854584232044305223091208440)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor030 first066_holo_map first066_hloc066 first066_hloc030
    first066_holo_dim first066_holo_nums first066_hentry030).trans
    (by decide +kernel)

theorem first066_column030 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1575 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 30)
    1575 first066_decode030
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 30)
    23865452385123749400000000000 0 1 ((-16854584232044305223091208440) + (-7010868153079444176908791560))
    (by rfl) first066_norm030 first066_real030 first066_imag030
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 30)
      66 66 30 30 (-16854584232044305223091208440) (-7010868153079444176908791560)
      (first066_perms 66) (first066_perms 30) first066_hnum030 first066_knum030)
    (by decide +kernel)

private theorem first066_decode031 :
    directData.decodePair 1612 = some (first066Pair 31) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1612]? = some (31,31)
  decide +kernel

private theorem first066_hxor031 :
    directData.pairXor (first066Pair 31) = 0 := by
  decide +kernel

private theorem first066_hloc031 :
    directData.holoLocations[pairNumber (first066Pair 31)]! = ⟨31,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry031 :
    IntegerQuarticData.holo0[4453]! = (-10867230747734739837421549860) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left031 :
    directData.orderedXor 66 31 = 24 := by
  decide +kernel

private theorem first066_mxor_right031 :
    directData.orderedXor 31 66 = 24 := by
  decide +kernel

private theorem first066_mloc_left031 :
    directData.mixedLocations[orderedPairNumber 66 31]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right031 :
    directData.mixedLocations[orderedPairNumber 31 66]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry031 :
    IntegerQuarticData.mixed2[455]! = (-12998221637389009562578450140) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum031 :
    integerGrams.Knum directData 66 31 31 66 = (-12998221637389009562578450140) := by
  exact (row_knum_of_queries integerGrams directData
    66 31 31 66 24 2 16 7 28 1 1 (-12998221637389009562578450140)
    IntegerQuarticData.mixed2 first066_mxor_left031 first066_mxor_right031
    first066_mixed_map024 first066_mloc_left031 first066_mloc_right031
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry031).trans
    (by decide +kernel)

private theorem first066_norm031 :
    normNumerator (first066Pair 66) (first066Pair 31) = 0 := by
  decide +kernel

private theorem first066_real031 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 31)).re = 1 := by
  decide +kernel

private theorem first066_imag031 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 31)).im = 0 := by
  decide +kernel

private theorem first066_hnum031 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 31) = (-10867230747734739837421549860) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 31) 0 0 66 31 67 1 1 (-10867230747734739837421549860)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor031 first066_holo_map first066_hloc066 first066_hloc031
    first066_holo_dim first066_holo_nums first066_hentry031).trans
    (by decide +kernel)

theorem first066_column031 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1612 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 31)
    1612 first066_decode031
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 31)
    23865452385123749400000000000 0 1 ((-10867230747734739837421549860) + (-12998221637389009562578450140))
    (by rfl) first066_norm031 first066_real031 first066_imag031
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 31)
      66 66 31 31 (-10867230747734739837421549860) (-12998221637389009562578450140)
      (first066_perms 66) (first066_perms 31) first066_hnum031 first066_knum031)
    (by decide +kernel)

private theorem first066_decode032 :
    directData.decodePair 1648 = some (first066Pair 32) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1648]? = some (32,32)
  decide +kernel

private theorem first066_hxor032 :
    directData.pairXor (first066Pair 32) = 0 := by
  decide +kernel

private theorem first066_hloc032 :
    directData.holoLocations[pairNumber (first066Pair 32)]! = ⟨32,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry032 :
    IntegerQuarticData.holo0[4454]! = (-10867230747734739837421549860) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left032 :
    directData.orderedXor 66 32 = 152 := by
  decide +kernel

private theorem first066_mxor_right032 :
    directData.orderedXor 32 66 = 152 := by
  decide +kernel

private theorem first066_mloc_left032 :
    directData.mixedLocations[orderedPairNumber 66 32]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right032 :
    directData.mixedLocations[orderedPairNumber 32 66]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry032 :
    IntegerQuarticData.mixed2[455]! = (-12998221637389009562578450140) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum032 :
    integerGrams.Knum directData 66 32 32 66 = (-12998221637389009562578450140) := by
  exact (row_knum_of_queries integerGrams directData
    66 32 32 66 152 2 16 7 28 1 1 (-12998221637389009562578450140)
    IntegerQuarticData.mixed2 first066_mxor_left032 first066_mxor_right032
    first066_mixed_map152 first066_mloc_left032 first066_mloc_right032
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry032).trans
    (by decide +kernel)

private theorem first066_norm032 :
    normNumerator (first066Pair 66) (first066Pair 32) = 0 := by
  decide +kernel

private theorem first066_real032 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 32)).re = 1 := by
  decide +kernel

private theorem first066_imag032 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 32)).im = 0 := by
  decide +kernel

private theorem first066_hnum032 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 32) = (-10867230747734739837421549860) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 32) 0 0 66 32 67 1 1 (-10867230747734739837421549860)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor032 first066_holo_map first066_hloc066 first066_hloc032
    first066_holo_dim first066_holo_nums first066_hentry032).trans
    (by decide +kernel)

theorem first066_column032 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1648 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 32)
    1648 first066_decode032
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 32)
    23865452385123749400000000000 0 1 ((-10867230747734739837421549860) + (-12998221637389009562578450140))
    (by rfl) first066_norm032 first066_real032 first066_imag032
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 32)
      66 66 32 32 (-10867230747734739837421549860) (-12998221637389009562578450140)
      (first066_perms 66) (first066_perms 32) first066_hnum032 first066_knum032)
    (by decide +kernel)

private theorem first066_decode033 :
    directData.decodePair 1683 = some (first066Pair 33) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1683]? = some (33,33)
  decide +kernel

private theorem first066_hxor033 :
    directData.pairXor (first066Pair 33) = 0 := by
  decide +kernel

private theorem first066_hloc033 :
    directData.holoLocations[pairNumber (first066Pair 33)]! = ⟨33,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry033 :
    IntegerQuarticData.holo0[4455]! = (-10867230747734739837421549860) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left033 :
    directData.orderedXor 66 33 = 144 := by
  decide +kernel

private theorem first066_mxor_right033 :
    directData.orderedXor 33 66 = 144 := by
  decide +kernel

private theorem first066_mloc_left033 :
    directData.mixedLocations[orderedPairNumber 66 33]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right033 :
    directData.mixedLocations[orderedPairNumber 33 66]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry033 :
    IntegerQuarticData.mixed2[455]! = (-12998221637389009562578450140) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum033 :
    integerGrams.Knum directData 66 33 33 66 = (-12998221637389009562578450140) := by
  exact (row_knum_of_queries integerGrams directData
    66 33 33 66 144 2 16 7 28 1 1 (-12998221637389009562578450140)
    IntegerQuarticData.mixed2 first066_mxor_left033 first066_mxor_right033
    first066_mixed_map144 first066_mloc_left033 first066_mloc_right033
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry033).trans
    (by decide +kernel)

private theorem first066_norm033 :
    normNumerator (first066Pair 66) (first066Pair 33) = 0 := by
  decide +kernel

private theorem first066_real033 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 33)).re = 1 := by
  decide +kernel

private theorem first066_imag033 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 33)).im = 0 := by
  decide +kernel

private theorem first066_hnum033 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 33) = (-10867230747734739837421549860) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 33) 0 0 66 33 67 1 1 (-10867230747734739837421549860)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor033 first066_holo_map first066_hloc066 first066_hloc033
    first066_holo_dim first066_holo_nums first066_hentry033).trans
    (by decide +kernel)

theorem first066_column033 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1683 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 33)
    1683 first066_decode033
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 33)
    23865452385123749400000000000 0 1 ((-10867230747734739837421549860) + (-12998221637389009562578450140))
    (by rfl) first066_norm033 first066_real033 first066_imag033
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 33)
      66 66 33 33 (-10867230747734739837421549860) (-12998221637389009562578450140)
      (first066_perms 66) (first066_perms 33) first066_hnum033 first066_knum033)
    (by decide +kernel)

private theorem first066_decode034 :
    directData.decodePair 1717 = some (first066Pair 34) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1717]? = some (34,34)
  decide +kernel

private theorem first066_hxor034 :
    directData.pairXor (first066Pair 34) = 0 := by
  decide +kernel

private theorem first066_hloc034 :
    directData.holoLocations[pairNumber (first066Pair 34)]! = ⟨34,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry034 :
    IntegerQuarticData.holo0[4456]! = (-10867230747734739837421549860) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left034 :
    directData.orderedXor 66 34 = 20 := by
  decide +kernel

private theorem first066_mxor_right034 :
    directData.orderedXor 34 66 = 20 := by
  decide +kernel

private theorem first066_mloc_left034 :
    directData.mixedLocations[orderedPairNumber 66 34]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right034 :
    directData.mixedLocations[orderedPairNumber 34 66]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry034 :
    IntegerQuarticData.mixed2[455]! = (-12998221637389009562578450140) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum034 :
    integerGrams.Knum directData 66 34 34 66 = (-12998221637389009562578450140) := by
  exact (row_knum_of_queries integerGrams directData
    66 34 34 66 20 2 16 7 28 1 1 (-12998221637389009562578450140)
    IntegerQuarticData.mixed2 first066_mxor_left034 first066_mxor_right034
    first066_mixed_map020 first066_mloc_left034 first066_mloc_right034
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry034).trans
    (by decide +kernel)

private theorem first066_norm034 :
    normNumerator (first066Pair 66) (first066Pair 34) = 0 := by
  decide +kernel

private theorem first066_real034 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 34)).re = 1 := by
  decide +kernel

private theorem first066_imag034 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 34)).im = 0 := by
  decide +kernel

private theorem first066_hnum034 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 34) = (-10867230747734739837421549860) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 34) 0 0 66 34 67 1 1 (-10867230747734739837421549860)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor034 first066_holo_map first066_hloc066 first066_hloc034
    first066_holo_dim first066_holo_nums first066_hentry034).trans
    (by decide +kernel)

theorem first066_column034 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1717 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 34)
    1717 first066_decode034
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 34)
    23865452385123749400000000000 0 1 ((-10867230747734739837421549860) + (-12998221637389009562578450140))
    (by rfl) first066_norm034 first066_real034 first066_imag034
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 34)
      66 66 34 34 (-10867230747734739837421549860) (-12998221637389009562578450140)
      (first066_perms 66) (first066_perms 34) first066_hnum034 first066_knum034)
    (by decide +kernel)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
