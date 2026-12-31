/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns056To062
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite first066_column056 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns056To062.first066_column056
   digest: Exact first066_column056 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Source-only modular First066 proposal. Elaboration and kernel checking
have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
private theorem first066_decode056 :
    directData.decodePair 2212 = some (first066Pair 56) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2212]? = some (56,56)
  decide +kernel

private theorem first066_hxor056 :
    directData.pairXor (first066Pair 56) = 0 := by
  decide +kernel

private theorem first066_hloc056 :
    directData.holoLocations[pairNumber (first066Pair 56)]! = ⟨56,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry056 :
    IntegerQuarticData.holo0[4478]! = 82559150183102409725700246840 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left056 :
    directData.orderedXor 66 56 = 1 := by
  decide +kernel

private theorem first066_mxor_right056 :
    directData.orderedXor 56 66 = 1 := by
  decide +kernel

private theorem first066_mloc_left056 :
    directData.mixedLocations[orderedPairNumber 66 56]! = ⟨39,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right056 :
    directData.mixedLocations[orderedPairNumber 56 66]! = ⟨29,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry056 :
    IntegerQuarticData.mixed1[1589]! = (-58693697797978660325700246840) := by
  apply row_array_entry_of_query
  unfold IntegerQuarticData.mixed1
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_knum056 :
    integerGrams.Knum directData 66 56 56 66 = (-58693697797978660325700246840) := by
  exact (row_knum_of_queries integerGrams directData
    66 56 56 66 1 1 39 29 40 1 1 (-58693697797978660325700246840)
    IntegerQuarticData.mixed1 first066_mxor_left056 first066_mxor_right056
    first066_mixed_map001 first066_mloc_left056 first066_mloc_right056
    first066_mixed_dim1 first066_mixed_nums1 first066_mentry056).trans
    (by decide +kernel)

private theorem first066_norm056 :
    normNumerator (first066Pair 66) (first066Pair 56) = 0 := by
  decide +kernel

private theorem first066_real056 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 56)).re = (-1) := by
  decide +kernel

private theorem first066_imag056 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 56)).im = 0 := by
  decide +kernel

private theorem first066_hnum056 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 56) = 82559150183102409725700246840 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 56) 0 0 66 56 67 1 1 82559150183102409725700246840
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor056 first066_holo_map first066_hloc066 first066_hloc056
    first066_holo_dim first066_holo_nums first066_hentry056).trans
    (by decide +kernel)

theorem first066_column056 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2212 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 56)
    2212 first066_decode056
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 56)
    23865452385123749400000000000 0 (-1) (82559150183102409725700246840 + (-58693697797978660325700246840))
    (by rfl) first066_norm056 first066_real056 first066_imag056
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 56)
      66 66 56 56 82559150183102409725700246840 (-58693697797978660325700246840)
      (first066_perms 66) (first066_perms 56) first066_hnum056 first066_knum056)
    (by decide +kernel)

private theorem first066_decode057 :
    directData.decodePair 2223 = some (first066Pair 57) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2223]? = some (57,57)
  decide +kernel

private theorem first066_hxor057 :
    directData.pairXor (first066Pair 57) = 0 := by
  decide +kernel

private theorem first066_hloc057 :
    directData.holoLocations[pairNumber (first066Pair 57)]! = ⟨57,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry057 :
    IntegerQuarticData.holo0[4479]! = (-16854584232044305223091208440) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left057 :
    directData.orderedXor 66 57 = 32 := by
  decide +kernel

private theorem first066_mxor_right057 :
    directData.orderedXor 57 66 = 32 := by
  decide +kernel

private theorem first066_mloc_left057 :
    directData.mixedLocations[orderedPairNumber 66 57]! = ⟨19,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right057 :
    directData.mixedLocations[orderedPairNumber 57 66]! = ⟨9,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry057 :
    IntegerQuarticData.mixed1[769]! = (-7010868153079444176908791560) := by
  apply row_array_entry_of_query
  unfold IntegerQuarticData.mixed1
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_knum057 :
    integerGrams.Knum directData 66 57 57 66 = (-7010868153079444176908791560) := by
  exact (row_knum_of_queries integerGrams directData
    66 57 57 66 32 1 19 9 40 1 1 (-7010868153079444176908791560)
    IntegerQuarticData.mixed1 first066_mxor_left057 first066_mxor_right057
    first066_mixed_map032 first066_mloc_left057 first066_mloc_right057
    first066_mixed_dim1 first066_mixed_nums1 first066_mentry057).trans
    (by decide +kernel)

private theorem first066_norm057 :
    normNumerator (first066Pair 66) (first066Pair 57) = 0 := by
  decide +kernel

private theorem first066_real057 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 57)).re = 1 := by
  decide +kernel

private theorem first066_imag057 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 57)).im = 0 := by
  decide +kernel

private theorem first066_hnum057 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 57) = (-16854584232044305223091208440) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 57) 0 0 66 57 67 1 1 (-16854584232044305223091208440)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor057 first066_holo_map first066_hloc066 first066_hloc057
    first066_holo_dim first066_holo_nums first066_hentry057).trans
    (by decide +kernel)

theorem first066_column057 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2223 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 57)
    2223 first066_decode057
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 57)
    23865452385123749400000000000 0 1 ((-16854584232044305223091208440) + (-7010868153079444176908791560))
    (by rfl) first066_norm057 first066_real057 first066_imag057
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 57)
      66 66 57 57 (-16854584232044305223091208440) (-7010868153079444176908791560)
      (first066_perms 66) (first066_perms 57) first066_hnum057 first066_knum057)
    (by decide +kernel)

private theorem first066_decode058 :
    directData.decodePair 2233 = some (first066Pair 58) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2233]? = some (58,58)
  decide +kernel

private theorem first066_hxor058 :
    directData.pairXor (first066Pair 58) = 0 := by
  decide +kernel

private theorem first066_hloc058 :
    directData.holoLocations[pairNumber (first066Pair 58)]! = ⟨58,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry058 :
    IntegerQuarticData.holo0[4480]! = (-10867230747734739837421549860) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left058 :
    directData.orderedXor 66 58 = 40 := by
  decide +kernel

private theorem first066_mxor_right058 :
    directData.orderedXor 58 66 = 40 := by
  decide +kernel

private theorem first066_mloc_left058 :
    directData.mixedLocations[orderedPairNumber 66 58]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right058 :
    directData.mixedLocations[orderedPairNumber 58 66]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry058 :
    IntegerQuarticData.mixed2[455]! = (-12998221637389009562578450140) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum058 :
    integerGrams.Knum directData 66 58 58 66 = (-12998221637389009562578450140) := by
  exact (row_knum_of_queries integerGrams directData
    66 58 58 66 40 2 16 7 28 1 1 (-12998221637389009562578450140)
    IntegerQuarticData.mixed2 first066_mxor_left058 first066_mxor_right058
    first066_mixed_map040 first066_mloc_left058 first066_mloc_right058
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry058).trans
    (by decide +kernel)

private theorem first066_norm058 :
    normNumerator (first066Pair 66) (first066Pair 58) = 0 := by
  decide +kernel

private theorem first066_real058 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 58)).re = 1 := by
  decide +kernel

private theorem first066_imag058 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 58)).im = 0 := by
  decide +kernel

private theorem first066_hnum058 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 58) = (-10867230747734739837421549860) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 58) 0 0 66 58 67 1 1 (-10867230747734739837421549860)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor058 first066_holo_map first066_hloc066 first066_hloc058
    first066_holo_dim first066_holo_nums first066_hentry058).trans
    (by decide +kernel)

theorem first066_column058 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2233 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 58)
    2233 first066_decode058
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 58)
    23865452385123749400000000000 0 1 ((-10867230747734739837421549860) + (-12998221637389009562578450140))
    (by rfl) first066_norm058 first066_real058 first066_imag058
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 58)
      66 66 58 58 (-10867230747734739837421549860) (-12998221637389009562578450140)
      (first066_perms 66) (first066_perms 58) first066_hnum058 first066_knum058)
    (by decide +kernel)

private theorem first066_decode059 :
    directData.decodePair 2242 = some (first066Pair 59) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2242]? = some (59,59)
  decide +kernel

private theorem first066_hxor059 :
    directData.pairXor (first066Pair 59) = 0 := by
  decide +kernel

private theorem first066_hloc059 :
    directData.holoLocations[pairNumber (first066Pair 59)]! = ⟨59,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry059 :
    IntegerQuarticData.holo0[4481]! = (-10867230747734739837421549860) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left059 :
    directData.orderedXor 66 59 = 168 := by
  decide +kernel

private theorem first066_mxor_right059 :
    directData.orderedXor 59 66 = 168 := by
  decide +kernel

private theorem first066_mloc_left059 :
    directData.mixedLocations[orderedPairNumber 66 59]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right059 :
    directData.mixedLocations[orderedPairNumber 59 66]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry059 :
    IntegerQuarticData.mixed2[455]! = (-12998221637389009562578450140) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum059 :
    integerGrams.Knum directData 66 59 59 66 = (-12998221637389009562578450140) := by
  exact (row_knum_of_queries integerGrams directData
    66 59 59 66 168 2 16 7 28 1 1 (-12998221637389009562578450140)
    IntegerQuarticData.mixed2 first066_mxor_left059 first066_mxor_right059
    first066_mixed_map168 first066_mloc_left059 first066_mloc_right059
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry059).trans
    (by decide +kernel)

private theorem first066_norm059 :
    normNumerator (first066Pair 66) (first066Pair 59) = 0 := by
  decide +kernel

private theorem first066_real059 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 59)).re = 1 := by
  decide +kernel

private theorem first066_imag059 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 59)).im = 0 := by
  decide +kernel

private theorem first066_hnum059 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 59) = (-10867230747734739837421549860) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 59) 0 0 66 59 67 1 1 (-10867230747734739837421549860)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor059 first066_holo_map first066_hloc066 first066_hloc059
    first066_holo_dim first066_holo_nums first066_hentry059).trans
    (by decide +kernel)

theorem first066_column059 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2242 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 59)
    2242 first066_decode059
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 59)
    23865452385123749400000000000 0 1 ((-10867230747734739837421549860) + (-12998221637389009562578450140))
    (by rfl) first066_norm059 first066_real059 first066_imag059
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 59)
      66 66 59 59 (-10867230747734739837421549860) (-12998221637389009562578450140)
      (first066_perms 66) (first066_perms 59) first066_hnum059 first066_knum059)
    (by decide +kernel)

private theorem first066_decode060 :
    directData.decodePair 2250 = some (first066Pair 60) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2250]? = some (60,60)
  decide +kernel

private theorem first066_hxor060 :
    directData.pairXor (first066Pair 60) = 0 := by
  decide +kernel

private theorem first066_hloc060 :
    directData.holoLocations[pairNumber (first066Pair 60)]! = ⟨60,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry060 :
    IntegerQuarticData.holo0[4482]! = (-10867230747734739837421549860) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left060 :
    directData.orderedXor 66 60 = 160 := by
  decide +kernel

private theorem first066_mxor_right060 :
    directData.orderedXor 60 66 = 160 := by
  decide +kernel

private theorem first066_mloc_left060 :
    directData.mixedLocations[orderedPairNumber 66 60]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right060 :
    directData.mixedLocations[orderedPairNumber 60 66]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry060 :
    IntegerQuarticData.mixed2[455]! = (-12998221637389009562578450140) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum060 :
    integerGrams.Knum directData 66 60 60 66 = (-12998221637389009562578450140) := by
  exact (row_knum_of_queries integerGrams directData
    66 60 60 66 160 2 16 7 28 1 1 (-12998221637389009562578450140)
    IntegerQuarticData.mixed2 first066_mxor_left060 first066_mxor_right060
    first066_mixed_map160 first066_mloc_left060 first066_mloc_right060
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry060).trans
    (by decide +kernel)

private theorem first066_norm060 :
    normNumerator (first066Pair 66) (first066Pair 60) = 0 := by
  decide +kernel

private theorem first066_real060 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 60)).re = 1 := by
  decide +kernel

private theorem first066_imag060 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 60)).im = 0 := by
  decide +kernel

private theorem first066_hnum060 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 60) = (-10867230747734739837421549860) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 60) 0 0 66 60 67 1 1 (-10867230747734739837421549860)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor060 first066_holo_map first066_hloc066 first066_hloc060
    first066_holo_dim first066_holo_nums first066_hentry060).trans
    (by decide +kernel)

theorem first066_column060 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2250 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 60)
    2250 first066_decode060
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 60)
    23865452385123749400000000000 0 1 ((-10867230747734739837421549860) + (-12998221637389009562578450140))
    (by rfl) first066_norm060 first066_real060 first066_imag060
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 60)
      66 66 60 60 (-10867230747734739837421549860) (-12998221637389009562578450140)
      (first066_perms 66) (first066_perms 60) first066_hnum060 first066_knum060)
    (by decide +kernel)

private theorem first066_decode061 :
    directData.decodePair 2257 = some (first066Pair 61) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2257]? = some (61,61)
  decide +kernel

private theorem first066_hxor061 :
    directData.pairXor (first066Pair 61) = 0 := by
  decide +kernel

private theorem first066_hloc061 :
    directData.holoLocations[pairNumber (first066Pair 61)]! = ⟨61,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry061 :
    IntegerQuarticData.holo0[4483]! = (-10867230747734739837421549860) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left061 :
    directData.orderedXor 66 61 = 36 := by
  decide +kernel

private theorem first066_mxor_right061 :
    directData.orderedXor 61 66 = 36 := by
  decide +kernel

private theorem first066_mloc_left061 :
    directData.mixedLocations[orderedPairNumber 66 61]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right061 :
    directData.mixedLocations[orderedPairNumber 61 66]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry061 :
    IntegerQuarticData.mixed2[455]! = (-12998221637389009562578450140) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum061 :
    integerGrams.Knum directData 66 61 61 66 = (-12998221637389009562578450140) := by
  exact (row_knum_of_queries integerGrams directData
    66 61 61 66 36 2 16 7 28 1 1 (-12998221637389009562578450140)
    IntegerQuarticData.mixed2 first066_mxor_left061 first066_mxor_right061
    first066_mixed_map036 first066_mloc_left061 first066_mloc_right061
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry061).trans
    (by decide +kernel)

private theorem first066_norm061 :
    normNumerator (first066Pair 66) (first066Pair 61) = 0 := by
  decide +kernel

private theorem first066_real061 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 61)).re = 1 := by
  decide +kernel

private theorem first066_imag061 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 61)).im = 0 := by
  decide +kernel

private theorem first066_hnum061 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 61) = (-10867230747734739837421549860) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 61) 0 0 66 61 67 1 1 (-10867230747734739837421549860)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor061 first066_holo_map first066_hloc066 first066_hloc061
    first066_holo_dim first066_holo_nums first066_hentry061).trans
    (by decide +kernel)

theorem first066_column061 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2257 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 61)
    2257 first066_decode061
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 61)
    23865452385123749400000000000 0 1 ((-10867230747734739837421549860) + (-12998221637389009562578450140))
    (by rfl) first066_norm061 first066_real061 first066_imag061
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 61)
      66 66 61 61 (-10867230747734739837421549860) (-12998221637389009562578450140)
      (first066_perms 66) (first066_perms 61) first066_hnum061 first066_knum061)
    (by decide +kernel)

private theorem first066_decode062 :
    directData.decodePair 2263 = some (first066Pair 62) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2263]? = some (62,62)
  decide +kernel

private theorem first066_hxor062 :
    directData.pairXor (first066Pair 62) = 0 := by
  decide +kernel

private theorem first066_hloc062 :
    directData.holoLocations[pairNumber (first066Pair 62)]! = ⟨62,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry062 :
    IntegerQuarticData.holo0[4484]! = (-10867230747734739837421549860) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left062 :
    directData.orderedXor 66 62 = 100 := by
  decide +kernel

private theorem first066_mxor_right062 :
    directData.orderedXor 62 66 = 100 := by
  decide +kernel

private theorem first066_mloc_left062 :
    directData.mixedLocations[orderedPairNumber 66 62]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right062 :
    directData.mixedLocations[orderedPairNumber 62 66]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry062 :
    IntegerQuarticData.mixed2[455]! = (-12998221637389009562578450140) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum062 :
    integerGrams.Knum directData 66 62 62 66 = (-12998221637389009562578450140) := by
  exact (row_knum_of_queries integerGrams directData
    66 62 62 66 100 2 16 7 28 1 1 (-12998221637389009562578450140)
    IntegerQuarticData.mixed2 first066_mxor_left062 first066_mxor_right062
    first066_mixed_map100 first066_mloc_left062 first066_mloc_right062
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry062).trans
    (by decide +kernel)

private theorem first066_norm062 :
    normNumerator (first066Pair 66) (first066Pair 62) = 0 := by
  decide +kernel

private theorem first066_real062 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 62)).re = 1 := by
  decide +kernel

private theorem first066_imag062 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 62)).im = 0 := by
  decide +kernel

private theorem first066_hnum062 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 62) = (-10867230747734739837421549860) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 62) 0 0 66 62 67 1 1 (-10867230747734739837421549860)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor062 first066_holo_map first066_hloc066 first066_hloc062
    first066_holo_dim first066_holo_nums first066_hentry062).trans
    (by decide +kernel)

theorem first066_column062 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2263 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 62)
    2263 first066_decode062
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 62)
    23865452385123749400000000000 0 1 ((-10867230747734739837421549860) + (-12998221637389009562578450140))
    (by rfl) first066_norm062 first066_real062 first066_imag062
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 62)
      66 66 62 62 (-10867230747734739837421549860) (-12998221637389009562578450140)
      (first066_perms 66) (first066_perms 62) first066_hnum062 first066_knum062)
    (by decide +kernel)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
