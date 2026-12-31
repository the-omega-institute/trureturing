/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns063To066
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite first066_coverage consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns063To066.first066_coverage
   digest: Exact first066_coverage prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Source-only modular First066 proposal. Elaboration and kernel checking
have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
private theorem first066_decode063 :
    directData.decodePair 2268 = some (first066Pair 63) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2268]? = some (63,63)
  decide +kernel

private theorem first066_hxor063 :
    directData.pairXor (first066Pair 63) = 0 := by
  decide +kernel

private theorem first066_hloc063 :
    directData.holoLocations[pairNumber (first066Pair 63)]! = ⟨63,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry063 :
    IntegerQuarticData.holo0[4485]! = (-10867230747734739837421549860) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left063 :
    directData.orderedXor 66 63 = 96 := by
  decide +kernel

private theorem first066_mxor_right063 :
    directData.orderedXor 63 66 = 96 := by
  decide +kernel

private theorem first066_mloc_left063 :
    directData.mixedLocations[orderedPairNumber 66 63]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right063 :
    directData.mixedLocations[orderedPairNumber 63 66]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry063 :
    IntegerQuarticData.mixed2[455]! = (-12998221637389009562578450140) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum063 :
    integerGrams.Knum directData 66 63 63 66 = (-12998221637389009562578450140) := by
  exact (row_knum_of_queries integerGrams directData
    66 63 63 66 96 2 16 7 28 1 1 (-12998221637389009562578450140)
    IntegerQuarticData.mixed2 first066_mxor_left063 first066_mxor_right063
    first066_mixed_map096 first066_mloc_left063 first066_mloc_right063
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry063).trans
    (by decide +kernel)

private theorem first066_norm063 :
    normNumerator (first066Pair 66) (first066Pair 63) = 0 := by
  decide +kernel

private theorem first066_real063 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 63)).re = 1 := by
  decide +kernel

private theorem first066_imag063 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 63)).im = 0 := by
  decide +kernel

private theorem first066_hnum063 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 63) = (-10867230747734739837421549860) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 63) 0 0 66 63 67 1 1 (-10867230747734739837421549860)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor063 first066_holo_map first066_hloc066 first066_hloc063
    first066_holo_dim first066_holo_nums first066_hentry063).trans
    (by decide +kernel)

theorem first066_column063 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2268 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 63)
    2268 first066_decode063
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 63)
    23865452385123749400000000000 0 1 ((-10867230747734739837421549860) + (-12998221637389009562578450140))
    (by rfl) first066_norm063 first066_real063 first066_imag063
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 63)
      66 66 63 63 (-10867230747734739837421549860) (-12998221637389009562578450140)
      (first066_perms 66) (first066_perms 63) first066_hnum063 first066_knum063)
    (by decide +kernel)

private theorem first066_decode064 :
    directData.decodePair 2272 = some (first066Pair 64) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2272]? = some (64,64)
  decide +kernel

private theorem first066_hxor064 :
    directData.pairXor (first066Pair 64) = 0 := by
  decide +kernel

private theorem first066_hloc064 :
    directData.holoLocations[pairNumber (first066Pair 64)]! = ⟨64,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry064 :
    IntegerQuarticData.holo0[4486]! = 82559150183102409725700246840 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left064 :
    directData.orderedXor 66 64 = 34 := by
  decide +kernel

private theorem first066_mxor_right064 :
    directData.orderedXor 64 66 = 34 := by
  decide +kernel

private theorem first066_mloc_left064 :
    directData.mixedLocations[orderedPairNumber 66 64]! = ⟨39,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right064 :
    directData.mixedLocations[orderedPairNumber 64 66]! = ⟨29,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry064 :
    IntegerQuarticData.mixed1[1589]! = (-58693697797978660325700246840) := by
  apply row_array_entry_of_query
  unfold IntegerQuarticData.mixed1
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_knum064 :
    integerGrams.Knum directData 66 64 64 66 = (-58693697797978660325700246840) := by
  exact (row_knum_of_queries integerGrams directData
    66 64 64 66 34 1 39 29 40 (-1) (-1) (-58693697797978660325700246840)
    IntegerQuarticData.mixed1 first066_mxor_left064 first066_mxor_right064
    first066_mixed_map034 first066_mloc_left064 first066_mloc_right064
    first066_mixed_dim1 first066_mixed_nums1 first066_mentry064).trans
    (by decide +kernel)

private theorem first066_norm064 :
    normNumerator (first066Pair 66) (first066Pair 64) = 0 := by
  decide +kernel

private theorem first066_real064 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 64)).re = (-1) := by
  decide +kernel

private theorem first066_imag064 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 64)).im = 0 := by
  decide +kernel

private theorem first066_hnum064 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 64) = 82559150183102409725700246840 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 64) 0 0 66 64 67 1 1 82559150183102409725700246840
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor064 first066_holo_map first066_hloc066 first066_hloc064
    first066_holo_dim first066_holo_nums first066_hentry064).trans
    (by decide +kernel)

theorem first066_column064 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2272 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 64)
    2272 first066_decode064
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 64)
    23865452385123749400000000000 0 (-1) (82559150183102409725700246840 + (-58693697797978660325700246840))
    (by rfl) first066_norm064 first066_real064 first066_imag064
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 64)
      66 66 64 64 82559150183102409725700246840 (-58693697797978660325700246840)
      (first066_perms 66) (first066_perms 64) first066_hnum064 first066_knum064)
    (by decide +kernel)

private theorem first066_decode065 :
    directData.decodePair 2275 = some (first066Pair 65) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2275]? = some (65,65)
  decide +kernel

private theorem first066_hxor065 :
    directData.pairXor (first066Pair 65) = 0 := by
  decide +kernel

private theorem first066_hloc065 :
    directData.holoLocations[pairNumber (first066Pair 65)]! = ⟨65,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry065 :
    IntegerQuarticData.holo0[4487]! = 82559150183102409725700246840 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left065 :
    directData.orderedXor 66 65 = 2 := by
  decide +kernel

private theorem first066_mxor_right065 :
    directData.orderedXor 65 66 = 2 := by
  decide +kernel

private theorem first066_mloc_left065 :
    directData.mixedLocations[orderedPairNumber 66 65]! = ⟨39,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right065 :
    directData.mixedLocations[orderedPairNumber 65 66]! = ⟨29,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry065 :
    IntegerQuarticData.mixed1[1589]! = (-58693697797978660325700246840) := by
  apply row_array_entry_of_query
  unfold IntegerQuarticData.mixed1
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_knum065 :
    integerGrams.Knum directData 66 65 65 66 = (-58693697797978660325700246840) := by
  exact (row_knum_of_queries integerGrams directData
    66 65 65 66 2 1 39 29 40 1 1 (-58693697797978660325700246840)
    IntegerQuarticData.mixed1 first066_mxor_left065 first066_mxor_right065
    first066_mixed_map002 first066_mloc_left065 first066_mloc_right065
    first066_mixed_dim1 first066_mixed_nums1 first066_mentry065).trans
    (by decide +kernel)

private theorem first066_norm065 :
    normNumerator (first066Pair 66) (first066Pair 65) = 0 := by
  decide +kernel

private theorem first066_real065 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 65)).re = (-1) := by
  decide +kernel

private theorem first066_imag065 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 65)).im = 0 := by
  decide +kernel

private theorem first066_hnum065 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 65) = 82559150183102409725700246840 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 65) 0 0 66 65 67 1 1 82559150183102409725700246840
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor065 first066_holo_map first066_hloc066 first066_hloc065
    first066_holo_dim first066_holo_nums first066_hentry065).trans
    (by decide +kernel)

theorem first066_column065 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2275 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 65)
    2275 first066_decode065
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 65)
    23865452385123749400000000000 0 (-1) (82559150183102409725700246840 + (-58693697797978660325700246840))
    (by rfl) first066_norm065 first066_real065 first066_imag065
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 65)
      66 66 65 65 82559150183102409725700246840 (-58693697797978660325700246840)
      (first066_perms 66) (first066_perms 65) first066_hnum065 first066_knum065)
    (by decide +kernel)

private theorem first066_decode066 :
    directData.decodePair 2277 = some (first066Pair 66) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2277]? = some (66,66)
  decide +kernel

private theorem first066_hentry066 :
    IntegerQuarticData.holo0[4488]! = 128695636848020381690104523970 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left066 :
    directData.orderedXor 66 66 = 0 := by
  decide +kernel

private theorem first066_mxor_right066 :
    directData.orderedXor 66 66 = 0 := by
  decide +kernel

private theorem first066_mloc_left066 :
    directData.mixedLocations[orderedPairNumber 66 66]! = ⟨66,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right066 :
    directData.mixedLocations[orderedPairNumber 66 66]! = ⟨66,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry066 :
    IntegerQuarticData.mixed0[4488]! = 38362529847845864109895476030 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.mixed0, Array.getElem?_append,
    Array.size_append, first066_mixed0_rows000_size, first066_mixed0_rows032_size]
  unfold IntegerQuarticData.mixed0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_knum066 :
    integerGrams.Knum directData 66 66 66 66 = 38362529847845864109895476030 := by
  exact (row_knum_of_queries integerGrams directData
    66 66 66 66 0 0 66 66 67 1 1 38362529847845864109895476030
    IntegerQuarticData.mixed0 first066_mxor_left066 first066_mxor_right066
    first066_mixed_map000 first066_mloc_left066 first066_mloc_right066
    first066_mixed_dim0 first066_mixed_nums0 first066_mentry066).trans
    (by decide +kernel)

private theorem first066_norm066 :
    normNumerator (first066Pair 66) (first066Pair 66) = 8 := by
  decide +kernel

private theorem first066_real066 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 66)).re = 1 := by
  decide +kernel

private theorem first066_imag066 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 66)).im = 0 := by
  decide +kernel

private theorem first066_hnum066 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 66) = 128695636848020381690104523970 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 66) 0 0 66 66 67 1 1 128695636848020381690104523970
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor066 first066_holo_map first066_hloc066 first066_hloc066
    first066_holo_dim first066_holo_nums first066_hentry066).trans
    (by decide +kernel)

theorem first066_column066 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2277 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 66)
    2277 first066_decode066
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 66)
    23865452385123749400000000000 8 1 (128695636848020381690104523970 + 38362529847845864109895476030)
    (by rfl) first066_norm066 first066_real066 first066_imag066
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 66)
      66 66 66 66 128695636848020381690104523970 38362529847845864109895476030
      (first066_perms 66) (first066_perms 66) first066_hnum066 first066_knum066)
    (by decide +kernel)

theorem first066_coverage :
    checkPairCoverage directData (first066Pair 66) = true := by
  exact row_coverage_of_columns directData (first066Pair 66)
    first066Columns first066_columns ⟨66, by decide⟩ first066_decode066

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
