/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns021To027
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite first066_column021 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns021To027.first066_column021
   digest: Exact first066_column021 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Source-only modular First066 proposal. Elaboration and kernel checking
have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
private theorem first066_decode021 :
    directData.decodePair 1197 = some (first066Pair 21) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1197]? = some (21,21)
  decide +kernel

private theorem first066_hxor021 :
    directData.pairXor (first066Pair 21) = 0 := by
  decide +kernel

private theorem first066_hloc021 :
    directData.holoLocations[pairNumber (first066Pair 21)]! = ⟨21,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry021 :
    IntegerQuarticData.holo0[4443]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left021 :
    directData.orderedXor 66 21 = 118 := by
  decide +kernel

private theorem first066_mxor_right021 :
    directData.orderedXor 21 66 = 118 := by
  decide +kernel

private theorem first066_mloc_left021 :
    directData.mixedLocations[orderedPairNumber 66 21]! = ⟨13,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right021 :
    directData.mixedLocations[orderedPairNumber 21 66]! = ⟨5,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry021 :
    IntegerQuarticData.mixed3[239]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum021 :
    integerGrams.Knum directData 66 21 21 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 21 21 66 118 3 13 5 18 (-1) (-1) 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left021 first066_mxor_right021
    first066_mixed_map118 first066_mloc_left021 first066_mloc_right021
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry021).trans
    (by decide +kernel)

private theorem first066_norm021 :
    normNumerator (first066Pair 66) (first066Pair 21) = 0 := by
  decide +kernel

private theorem first066_real021 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 21)).re = (-1) := by
  decide +kernel

private theorem first066_imag021 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 21)).im = 0 := by
  decide +kernel

private theorem first066_hnum021 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 21) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 21) 0 0 66 21 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor021 first066_holo_map first066_hloc066 first066_hloc021
    first066_holo_dim first066_holo_nums first066_hentry021).trans
    (by decide +kernel)

theorem first066_column021 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1197 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 21)
    1197 first066_decode021
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 21)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm021 first066_real021 first066_imag021
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 21)
      66 66 21 21 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 21) first066_hnum021 first066_knum021)
    (by decide +kernel)

private theorem first066_decode022 :
    directData.decodePair 1243 = some (first066Pair 22) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1243]? = some (22,22)
  decide +kernel

private theorem first066_hxor022 :
    directData.pairXor (first066Pair 22) = 0 := by
  decide +kernel

private theorem first066_hloc022 :
    directData.holoLocations[pairNumber (first066Pair 22)]! = ⟨22,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry022 :
    IntegerQuarticData.holo0[4444]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left022 :
    directData.orderedXor 66 22 = 114 := by
  decide +kernel

private theorem first066_mxor_right022 :
    directData.orderedXor 22 66 = 114 := by
  decide +kernel

private theorem first066_mloc_left022 :
    directData.mixedLocations[orderedPairNumber 66 22]! = ⟨13,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right022 :
    directData.mixedLocations[orderedPairNumber 22 66]! = ⟨5,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry022 :
    IntegerQuarticData.mixed3[239]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum022 :
    integerGrams.Knum directData 66 22 22 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 22 22 66 114 3 13 5 18 (-1) (-1) 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left022 first066_mxor_right022
    first066_mixed_map114 first066_mloc_left022 first066_mloc_right022
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry022).trans
    (by decide +kernel)

private theorem first066_norm022 :
    normNumerator (first066Pair 66) (first066Pair 22) = 0 := by
  decide +kernel

private theorem first066_real022 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 22)).re = (-1) := by
  decide +kernel

private theorem first066_imag022 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 22)).im = 0 := by
  decide +kernel

private theorem first066_hnum022 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 22) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 22) 0 0 66 22 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor022 first066_holo_map first066_hloc066 first066_hloc022
    first066_holo_dim first066_holo_nums first066_hentry022).trans
    (by decide +kernel)

theorem first066_column022 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1243 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 22)
    1243 first066_decode022
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 22)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm022 first066_real022 first066_imag022
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 22)
      66 66 22 22 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 22) first066_hnum022 first066_knum022)
    (by decide +kernel)

private theorem first066_decode023 :
    directData.decodePair 1288 = some (first066Pair 23) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1288]? = some (23,23)
  decide +kernel

private theorem first066_hxor023 :
    directData.pairXor (first066Pair 23) = 0 := by
  decide +kernel

private theorem first066_hloc023 :
    directData.holoLocations[pairNumber (first066Pair 23)]! = ⟨23,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry023 :
    IntegerQuarticData.holo0[4445]! = 4303256926187669454648550998 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left023 :
    directData.orderedXor 66 23 = 18 := by
  decide +kernel

private theorem first066_mxor_right023 :
    directData.orderedXor 23 66 = 18 := by
  decide +kernel

private theorem first066_mloc_left023 :
    directData.mixedLocations[orderedPairNumber 66 23]! = ⟨19,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right023 :
    directData.mixedLocations[orderedPairNumber 23 66]! = ⟨8,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry023 :
    IntegerQuarticData.mixed2[540]! = 19562195458936079945351449002 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum023 :
    integerGrams.Knum directData 66 23 23 66 = 19562195458936079945351449002 := by
  exact (row_knum_of_queries integerGrams directData
    66 23 23 66 18 2 19 8 28 1 1 19562195458936079945351449002
    IntegerQuarticData.mixed2 first066_mxor_left023 first066_mxor_right023
    first066_mixed_map018 first066_mloc_left023 first066_mloc_right023
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry023).trans
    (by decide +kernel)

private theorem first066_norm023 :
    normNumerator (first066Pair 66) (first066Pair 23) = 0 := by
  decide +kernel

private theorem first066_real023 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 23)).re = (-1) := by
  decide +kernel

private theorem first066_imag023 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 23)).im = 0 := by
  decide +kernel

private theorem first066_hnum023 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 23) = 4303256926187669454648550998 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 23) 0 0 66 23 67 1 1 4303256926187669454648550998
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor023 first066_holo_map first066_hloc066 first066_hloc023
    first066_holo_dim first066_holo_nums first066_hentry023).trans
    (by decide +kernel)

theorem first066_column023 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1288 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 23)
    1288 first066_decode023
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 23)
    23865452385123749400000000000 0 (-1) (4303256926187669454648550998 + 19562195458936079945351449002)
    (by rfl) first066_norm023 first066_real023 first066_imag023
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 23)
      66 66 23 23 4303256926187669454648550998 19562195458936079945351449002
      (first066_perms 66) (first066_perms 23) first066_hnum023 first066_knum023)
    (by decide +kernel)

private theorem first066_decode024 :
    directData.decodePair 1332 = some (first066Pair 24) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1332]? = some (24,24)
  decide +kernel

private theorem first066_hxor024 :
    directData.pairXor (first066Pair 24) = 0 := by
  decide +kernel

private theorem first066_hloc024 :
    directData.holoLocations[pairNumber (first066Pair 24)]! = ⟨24,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry024 :
    IntegerQuarticData.holo0[4446]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left024 :
    directData.orderedXor 66 24 = 26 := by
  decide +kernel

private theorem first066_mxor_right024 :
    directData.orderedXor 24 66 = 26 := by
  decide +kernel

private theorem first066_mloc_left024 :
    directData.mixedLocations[orderedPairNumber 66 24]! = ⟨13,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right024 :
    directData.mixedLocations[orderedPairNumber 24 66]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry024 :
    IntegerQuarticData.mixed3[239]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum024 :
    integerGrams.Knum directData 66 24 24 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 24 24 66 26 3 13 5 18 1 1 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left024 first066_mxor_right024
    first066_mixed_map026 first066_mloc_left024 first066_mloc_right024
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry024).trans
    (by decide +kernel)

private theorem first066_norm024 :
    normNumerator (first066Pair 66) (first066Pair 24) = 0 := by
  decide +kernel

private theorem first066_real024 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 24)).re = (-1) := by
  decide +kernel

private theorem first066_imag024 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 24)).im = 0 := by
  decide +kernel

private theorem first066_hnum024 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 24) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 24) 0 0 66 24 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor024 first066_holo_map first066_hloc066 first066_hloc024
    first066_holo_dim first066_holo_nums first066_hentry024).trans
    (by decide +kernel)

theorem first066_column024 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1332 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 24)
    1332 first066_decode024
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 24)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm024 first066_real024 first066_imag024
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 24)
      66 66 24 24 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 24) first066_hnum024 first066_knum024)
    (by decide +kernel)

private theorem first066_decode025 :
    directData.decodePair 1375 = some (first066Pair 25) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1375]? = some (25,25)
  decide +kernel

private theorem first066_hxor025 :
    directData.pairXor (first066Pair 25) = 0 := by
  decide +kernel

private theorem first066_hloc025 :
    directData.holoLocations[pairNumber (first066Pair 25)]! = ⟨25,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry025 :
    IntegerQuarticData.holo0[4447]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left025 :
    directData.orderedXor 66 25 = 154 := by
  decide +kernel

private theorem first066_mxor_right025 :
    directData.orderedXor 25 66 = 154 := by
  decide +kernel

private theorem first066_mloc_left025 :
    directData.mixedLocations[orderedPairNumber 66 25]! = ⟨13,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right025 :
    directData.mixedLocations[orderedPairNumber 25 66]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry025 :
    IntegerQuarticData.mixed3[239]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum025 :
    integerGrams.Knum directData 66 25 25 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 25 25 66 154 3 13 5 18 1 1 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left025 first066_mxor_right025
    first066_mixed_map154 first066_mloc_left025 first066_mloc_right025
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry025).trans
    (by decide +kernel)

private theorem first066_norm025 :
    normNumerator (first066Pair 66) (first066Pair 25) = 0 := by
  decide +kernel

private theorem first066_real025 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 25)).re = (-1) := by
  decide +kernel

private theorem first066_imag025 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 25)).im = 0 := by
  decide +kernel

private theorem first066_hnum025 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 25) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 25) 0 0 66 25 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor025 first066_holo_map first066_hloc066 first066_hloc025
    first066_holo_dim first066_holo_nums first066_hentry025).trans
    (by decide +kernel)

theorem first066_column025 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1375 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 25)
    1375 first066_decode025
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 25)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm025 first066_real025 first066_imag025
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 25)
      66 66 25 25 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 25) first066_hnum025 first066_knum025)
    (by decide +kernel)

private theorem first066_decode026 :
    directData.decodePair 1417 = some (first066Pair 26) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1417]? = some (26,26)
  decide +kernel

private theorem first066_hxor026 :
    directData.pairXor (first066Pair 26) = 0 := by
  decide +kernel

private theorem first066_hloc026 :
    directData.holoLocations[pairNumber (first066Pair 26)]! = ⟨26,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry026 :
    IntegerQuarticData.holo0[4448]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left026 :
    directData.orderedXor 66 26 = 146 := by
  decide +kernel

private theorem first066_mxor_right026 :
    directData.orderedXor 26 66 = 146 := by
  decide +kernel

private theorem first066_mloc_left026 :
    directData.mixedLocations[orderedPairNumber 66 26]! = ⟨13,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right026 :
    directData.mixedLocations[orderedPairNumber 26 66]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry026 :
    IntegerQuarticData.mixed3[239]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum026 :
    integerGrams.Knum directData 66 26 26 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 26 26 66 146 3 13 5 18 1 1 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left026 first066_mxor_right026
    first066_mixed_map146 first066_mloc_left026 first066_mloc_right026
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry026).trans
    (by decide +kernel)

private theorem first066_norm026 :
    normNumerator (first066Pair 66) (first066Pair 26) = 0 := by
  decide +kernel

private theorem first066_real026 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 26)).re = (-1) := by
  decide +kernel

private theorem first066_imag026 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 26)).im = 0 := by
  decide +kernel

private theorem first066_hnum026 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 26) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 26) 0 0 66 26 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor026 first066_holo_map first066_hloc066 first066_hloc026
    first066_holo_dim first066_holo_nums first066_hentry026).trans
    (by decide +kernel)

theorem first066_column026 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1417 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 26)
    1417 first066_decode026
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 26)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm026 first066_real026 first066_imag026
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 26)
      66 66 26 26 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 26) first066_hnum026 first066_knum026)
    (by decide +kernel)

private theorem first066_decode027 :
    directData.decodePair 1458 = some (first066Pair 27) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1458]? = some (27,27)
  decide +kernel

private theorem first066_hxor027 :
    directData.pairXor (first066Pair 27) = 0 := by
  decide +kernel

private theorem first066_hloc027 :
    directData.holoLocations[pairNumber (first066Pair 27)]! = ⟨27,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry027 :
    IntegerQuarticData.holo0[4449]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left027 :
    directData.orderedXor 66 27 = 22 := by
  decide +kernel

private theorem first066_mxor_right027 :
    directData.orderedXor 27 66 = 22 := by
  decide +kernel

private theorem first066_mloc_left027 :
    directData.mixedLocations[orderedPairNumber 66 27]! = ⟨13,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right027 :
    directData.mixedLocations[orderedPairNumber 27 66]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry027 :
    IntegerQuarticData.mixed3[239]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum027 :
    integerGrams.Knum directData 66 27 27 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 27 27 66 22 3 13 5 18 1 1 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left027 first066_mxor_right027
    first066_mixed_map022 first066_mloc_left027 first066_mloc_right027
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry027).trans
    (by decide +kernel)

private theorem first066_norm027 :
    normNumerator (first066Pair 66) (first066Pair 27) = 0 := by
  decide +kernel

private theorem first066_real027 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 27)).re = (-1) := by
  decide +kernel

private theorem first066_imag027 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 27)).im = 0 := by
  decide +kernel

private theorem first066_hnum027 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 27) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 27) 0 0 66 27 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor027 first066_holo_map first066_hloc066 first066_hloc027
    first066_holo_dim first066_holo_nums first066_hentry027).trans
    (by decide +kernel)

theorem first066_column027 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1458 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 27)
    1458 first066_decode027
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 27)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm027 first066_real027 first066_imag027
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 27)
      66 66 27 27 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 27) first066_hnum027 first066_knum027)
    (by decide +kernel)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
