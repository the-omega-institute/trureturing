/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns035To041
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite first066_column035 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns035To041.first066_column035
   digest: Exact first066_column035 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Source-only modular First066 proposal. Elaboration and kernel checking
have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
private theorem first066_decode035 :
    directData.decodePair 1750 = some (first066Pair 35) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1750]? = some (35,35)
  decide +kernel

private theorem first066_hxor035 :
    directData.pairXor (first066Pair 35) = 0 := by
  decide +kernel

private theorem first066_hloc035 :
    directData.holoLocations[pairNumber (first066Pair 35)]! = ⟨35,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry035 :
    IntegerQuarticData.holo0[4457]! = (-10867230747734739837421549860) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left035 :
    directData.orderedXor 66 35 = 84 := by
  decide +kernel

private theorem first066_mxor_right035 :
    directData.orderedXor 35 66 = 84 := by
  decide +kernel

private theorem first066_mloc_left035 :
    directData.mixedLocations[orderedPairNumber 66 35]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right035 :
    directData.mixedLocations[orderedPairNumber 35 66]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry035 :
    IntegerQuarticData.mixed2[455]! = (-12998221637389009562578450140) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum035 :
    integerGrams.Knum directData 66 35 35 66 = (-12998221637389009562578450140) := by
  exact (row_knum_of_queries integerGrams directData
    66 35 35 66 84 2 16 7 28 1 1 (-12998221637389009562578450140)
    IntegerQuarticData.mixed2 first066_mxor_left035 first066_mxor_right035
    first066_mixed_map084 first066_mloc_left035 first066_mloc_right035
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry035).trans
    (by decide +kernel)

private theorem first066_norm035 :
    normNumerator (first066Pair 66) (first066Pair 35) = 0 := by
  decide +kernel

private theorem first066_real035 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 35)).re = 1 := by
  decide +kernel

private theorem first066_imag035 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 35)).im = 0 := by
  decide +kernel

private theorem first066_hnum035 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 35) = (-10867230747734739837421549860) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 35) 0 0 66 35 67 1 1 (-10867230747734739837421549860)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor035 first066_holo_map first066_hloc066 first066_hloc035
    first066_holo_dim first066_holo_nums first066_hentry035).trans
    (by decide +kernel)

theorem first066_column035 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1750 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 35)
    1750 first066_decode035
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 35)
    23865452385123749400000000000 0 1 ((-10867230747734739837421549860) + (-12998221637389009562578450140))
    (by rfl) first066_norm035 first066_real035 first066_imag035
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 35)
      66 66 35 35 (-10867230747734739837421549860) (-12998221637389009562578450140)
      (first066_perms 66) (first066_perms 35) first066_hnum035 first066_knum035)
    (by decide +kernel)

private theorem first066_decode036 :
    directData.decodePair 1782 = some (first066Pair 36) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1782]? = some (36,36)
  decide +kernel

private theorem first066_hxor036 :
    directData.pairXor (first066Pair 36) = 0 := by
  decide +kernel

private theorem first066_hloc036 :
    directData.holoLocations[pairNumber (first066Pair 36)]! = ⟨36,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry036 :
    IntegerQuarticData.holo0[4458]! = (-10867230747734739837421549860) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left036 :
    directData.orderedXor 66 36 = 80 := by
  decide +kernel

private theorem first066_mxor_right036 :
    directData.orderedXor 36 66 = 80 := by
  decide +kernel

private theorem first066_mloc_left036 :
    directData.mixedLocations[orderedPairNumber 66 36]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right036 :
    directData.mixedLocations[orderedPairNumber 36 66]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry036 :
    IntegerQuarticData.mixed2[455]! = (-12998221637389009562578450140) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum036 :
    integerGrams.Knum directData 66 36 36 66 = (-12998221637389009562578450140) := by
  exact (row_knum_of_queries integerGrams directData
    66 36 36 66 80 2 16 7 28 1 1 (-12998221637389009562578450140)
    IntegerQuarticData.mixed2 first066_mxor_left036 first066_mxor_right036
    first066_mixed_map080 first066_mloc_left036 first066_mloc_right036
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry036).trans
    (by decide +kernel)

private theorem first066_norm036 :
    normNumerator (first066Pair 66) (first066Pair 36) = 0 := by
  decide +kernel

private theorem first066_real036 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 36)).re = 1 := by
  decide +kernel

private theorem first066_imag036 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 36)).im = 0 := by
  decide +kernel

private theorem first066_hnum036 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 36) = (-10867230747734739837421549860) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 36) 0 0 66 36 67 1 1 (-10867230747734739837421549860)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor036 first066_holo_map first066_hloc066 first066_hloc036
    first066_holo_dim first066_holo_nums first066_hentry036).trans
    (by decide +kernel)

theorem first066_column036 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1782 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 36)
    1782 first066_decode036
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 36)
    23865452385123749400000000000 0 1 ((-10867230747734739837421549860) + (-12998221637389009562578450140))
    (by rfl) first066_norm036 first066_real036 first066_imag036
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 36)
      66 66 36 36 (-10867230747734739837421549860) (-12998221637389009562578450140)
      (first066_perms 66) (first066_perms 36) first066_hnum036 first066_knum036)
    (by decide +kernel)

private theorem first066_decode037 :
    directData.decodePair 1813 = some (first066Pair 37) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1813]? = some (37,37)
  decide +kernel

private theorem first066_hxor037 :
    directData.pairXor (first066Pair 37) = 0 := by
  decide +kernel

private theorem first066_hloc037 :
    directData.holoLocations[pairNumber (first066Pair 37)]! = ⟨37,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry037 :
    IntegerQuarticData.holo0[4459]! = 4303256926187669454648550998 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left037 :
    directData.orderedXor 66 37 = 49 := by
  decide +kernel

private theorem first066_mxor_right037 :
    directData.orderedXor 37 66 = 49 := by
  decide +kernel

private theorem first066_mloc_left037 :
    directData.mixedLocations[orderedPairNumber 66 37]! = ⟨25,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right037 :
    directData.mixedLocations[orderedPairNumber 37 66]! = ⟨20,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry037 :
    IntegerQuarticData.mixed2[720]! = 19562195458936079945351449002 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum037 :
    integerGrams.Knum directData 66 37 37 66 = 19562195458936079945351449002 := by
  exact (row_knum_of_queries integerGrams directData
    66 37 37 66 49 2 25 20 28 (-1) (-1) 19562195458936079945351449002
    IntegerQuarticData.mixed2 first066_mxor_left037 first066_mxor_right037
    first066_mixed_map049 first066_mloc_left037 first066_mloc_right037
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry037).trans
    (by decide +kernel)

private theorem first066_norm037 :
    normNumerator (first066Pair 66) (first066Pair 37) = 0 := by
  decide +kernel

private theorem first066_real037 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 37)).re = (-1) := by
  decide +kernel

private theorem first066_imag037 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 37)).im = 0 := by
  decide +kernel

private theorem first066_hnum037 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 37) = 4303256926187669454648550998 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 37) 0 0 66 37 67 1 1 4303256926187669454648550998
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor037 first066_holo_map first066_hloc066 first066_hloc037
    first066_holo_dim first066_holo_nums first066_hentry037).trans
    (by decide +kernel)

theorem first066_column037 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1813 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 37)
    1813 first066_decode037
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 37)
    23865452385123749400000000000 0 (-1) (4303256926187669454648550998 + 19562195458936079945351449002)
    (by rfl) first066_norm037 first066_real037 first066_imag037
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 37)
      66 66 37 37 4303256926187669454648550998 19562195458936079945351449002
      (first066_perms 66) (first066_perms 37) first066_hnum037 first066_knum037)
    (by decide +kernel)

private theorem first066_decode038 :
    directData.decodePair 1843 = some (first066Pair 38) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1843]? = some (38,38)
  decide +kernel

private theorem first066_hxor038 :
    directData.pairXor (first066Pair 38) = 0 := by
  decide +kernel

private theorem first066_hloc038 :
    directData.holoLocations[pairNumber (first066Pair 38)]! = ⟨38,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry038 :
    IntegerQuarticData.holo0[4460]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left038 :
    directData.orderedXor 66 38 = 57 := by
  decide +kernel

private theorem first066_mxor_right038 :
    directData.orderedXor 38 66 = 57 := by
  decide +kernel

private theorem first066_mloc_left038 :
    directData.mixedLocations[orderedPairNumber 66 38]! = ⟨17,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right038 :
    directData.mixedLocations[orderedPairNumber 38 66]! = ⟨14,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry038 :
    IntegerQuarticData.mixed3[320]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum038 :
    integerGrams.Knum directData 66 38 38 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 38 38 66 57 3 17 14 18 (-1) (-1) 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left038 first066_mxor_right038
    first066_mixed_map057 first066_mloc_left038 first066_mloc_right038
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry038).trans
    (by decide +kernel)

private theorem first066_norm038 :
    normNumerator (first066Pair 66) (first066Pair 38) = 0 := by
  decide +kernel

private theorem first066_real038 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 38)).re = (-1) := by
  decide +kernel

private theorem first066_imag038 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 38)).im = 0 := by
  decide +kernel

private theorem first066_hnum038 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 38) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 38) 0 0 66 38 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor038 first066_holo_map first066_hloc066 first066_hloc038
    first066_holo_dim first066_holo_nums first066_hentry038).trans
    (by decide +kernel)

theorem first066_column038 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1843 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 38)
    1843 first066_decode038
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 38)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm038 first066_real038 first066_imag038
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 38)
      66 66 38 38 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 38) first066_hnum038 first066_knum038)
    (by decide +kernel)

private theorem first066_decode039 :
    directData.decodePair 1872 = some (first066Pair 39) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1872]? = some (39,39)
  decide +kernel

private theorem first066_hxor039 :
    directData.pairXor (first066Pair 39) = 0 := by
  decide +kernel

private theorem first066_hloc039 :
    directData.holoLocations[pairNumber (first066Pair 39)]! = ⟨39,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry039 :
    IntegerQuarticData.holo0[4461]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left039 :
    directData.orderedXor 66 39 = 185 := by
  decide +kernel

private theorem first066_mxor_right039 :
    directData.orderedXor 39 66 = 185 := by
  decide +kernel

private theorem first066_mloc_left039 :
    directData.mixedLocations[orderedPairNumber 66 39]! = ⟨17,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right039 :
    directData.mixedLocations[orderedPairNumber 39 66]! = ⟨14,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry039 :
    IntegerQuarticData.mixed3[320]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum039 :
    integerGrams.Knum directData 66 39 39 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 39 39 66 185 3 17 14 18 (-1) (-1) 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left039 first066_mxor_right039
    first066_mixed_map185 first066_mloc_left039 first066_mloc_right039
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry039).trans
    (by decide +kernel)

private theorem first066_norm039 :
    normNumerator (first066Pair 66) (first066Pair 39) = 0 := by
  decide +kernel

private theorem first066_real039 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 39)).re = (-1) := by
  decide +kernel

private theorem first066_imag039 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 39)).im = 0 := by
  decide +kernel

private theorem first066_hnum039 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 39) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 39) 0 0 66 39 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor039 first066_holo_map first066_hloc066 first066_hloc039
    first066_holo_dim first066_holo_nums first066_hentry039).trans
    (by decide +kernel)

theorem first066_column039 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1872 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 39)
    1872 first066_decode039
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 39)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm039 first066_real039 first066_imag039
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 39)
      66 66 39 39 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 39) first066_hnum039 first066_knum039)
    (by decide +kernel)

private theorem first066_decode040 :
    directData.decodePair 1900 = some (first066Pair 40) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1900]? = some (40,40)
  decide +kernel

private theorem first066_hxor040 :
    directData.pairXor (first066Pair 40) = 0 := by
  decide +kernel

private theorem first066_hloc040 :
    directData.holoLocations[pairNumber (first066Pair 40)]! = ⟨40,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry040 :
    IntegerQuarticData.holo0[4462]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left040 :
    directData.orderedXor 66 40 = 177 := by
  decide +kernel

private theorem first066_mxor_right040 :
    directData.orderedXor 40 66 = 177 := by
  decide +kernel

private theorem first066_mloc_left040 :
    directData.mixedLocations[orderedPairNumber 66 40]! = ⟨17,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right040 :
    directData.mixedLocations[orderedPairNumber 40 66]! = ⟨14,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry040 :
    IntegerQuarticData.mixed3[320]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum040 :
    integerGrams.Knum directData 66 40 40 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 40 40 66 177 3 17 14 18 (-1) (-1) 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left040 first066_mxor_right040
    first066_mixed_map177 first066_mloc_left040 first066_mloc_right040
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry040).trans
    (by decide +kernel)

private theorem first066_norm040 :
    normNumerator (first066Pair 66) (first066Pair 40) = 0 := by
  decide +kernel

private theorem first066_real040 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 40)).re = (-1) := by
  decide +kernel

private theorem first066_imag040 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 40)).im = 0 := by
  decide +kernel

private theorem first066_hnum040 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 40) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 40) 0 0 66 40 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor040 first066_holo_map first066_hloc066 first066_hloc040
    first066_holo_dim first066_holo_nums first066_hentry040).trans
    (by decide +kernel)

theorem first066_column040 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1900 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 40)
    1900 first066_decode040
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 40)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm040 first066_real040 first066_imag040
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 40)
      66 66 40 40 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 40) first066_hnum040 first066_knum040)
    (by decide +kernel)

private theorem first066_decode041 :
    directData.decodePair 1927 = some (first066Pair 41) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1927]? = some (41,41)
  decide +kernel

private theorem first066_hxor041 :
    directData.pairXor (first066Pair 41) = 0 := by
  decide +kernel

private theorem first066_hloc041 :
    directData.holoLocations[pairNumber (first066Pair 41)]! = ⟨41,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry041 :
    IntegerQuarticData.holo0[4463]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left041 :
    directData.orderedXor 66 41 = 53 := by
  decide +kernel

private theorem first066_mxor_right041 :
    directData.orderedXor 41 66 = 53 := by
  decide +kernel

private theorem first066_mloc_left041 :
    directData.mixedLocations[orderedPairNumber 66 41]! = ⟨17,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right041 :
    directData.mixedLocations[orderedPairNumber 41 66]! = ⟨14,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry041 :
    IntegerQuarticData.mixed3[320]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum041 :
    integerGrams.Knum directData 66 41 41 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 41 41 66 53 3 17 14 18 (-1) (-1) 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left041 first066_mxor_right041
    first066_mixed_map053 first066_mloc_left041 first066_mloc_right041
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry041).trans
    (by decide +kernel)

private theorem first066_norm041 :
    normNumerator (first066Pair 66) (first066Pair 41) = 0 := by
  decide +kernel

private theorem first066_real041 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 41)).re = (-1) := by
  decide +kernel

private theorem first066_imag041 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 41)).im = 0 := by
  decide +kernel

private theorem first066_hnum041 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 41) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 41) 0 0 66 41 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor041 first066_holo_map first066_hloc066 first066_hloc041
    first066_holo_dim first066_holo_nums first066_hentry041).trans
    (by decide +kernel)

theorem first066_column041 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1927 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 41)
    1927 first066_decode041
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 41)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm041 first066_real041 first066_imag041
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 41)
      66 66 41 41 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 41) first066_hnum041 first066_knum041)
    (by decide +kernel)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
