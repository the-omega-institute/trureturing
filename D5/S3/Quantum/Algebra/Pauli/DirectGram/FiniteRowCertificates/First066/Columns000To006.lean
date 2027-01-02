/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns000To006
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite first066_column000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns000To006.first066_column000
   digest: Exact first066_column000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Source-only modular First066 proposal. Elaboration and kernel checking
have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
private theorem first066_decode000 :
    directData.decodePair 0 = some (first066Pair 0) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[0]? = some (0,0)
  decide +kernel

private theorem first066_hxor000 :
    directData.pairXor (first066Pair 0) = 0 := by
  decide +kernel

private theorem first066_hloc000 :
    directData.holoLocations[pairNumber (first066Pair 0)]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry000 :
    IntegerQuarticData.holo0[4422]! = 13135302069803622023860130040 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left000 :
    directData.orderedXor 66 0 = 48 := by
  decide +kernel

private theorem first066_mxor_right000 :
    directData.orderedXor 0 66 = 48 := by
  decide +kernel

private theorem first066_mloc_left000 :
    directData.mixedLocations[orderedPairNumber 66 0]! = ⟨17,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right000 :
    directData.mixedLocations[orderedPairNumber 0 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry000 :
    IntegerQuarticData.mixed2[476]! = (-37000754454927371423860130040) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum000 :
    integerGrams.Knum directData 66 0 0 66 = (-37000754454927371423860130040) := by
  exact (row_knum_of_queries integerGrams directData
    66 0 0 66 48 2 17 0 28 1 1 (-37000754454927371423860130040)
    IntegerQuarticData.mixed2 first066_mxor_left000 first066_mxor_right000
    first066_mixed_map048 first066_mloc_left000 first066_mloc_right000
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry000).trans
    (by decide +kernel)

private theorem first066_norm000 :
    normNumerator (first066Pair 66) (first066Pair 0) = 0 := by
  decide +kernel

private theorem first066_real000 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 0)).re = 1 := by
  decide +kernel

private theorem first066_imag000 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 0)).im = 0 := by
  decide +kernel

private theorem first066_hnum000 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 0) = 13135302069803622023860130040 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 0) 0 0 66 0 67 1 1 13135302069803622023860130040
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor000 first066_holo_map first066_hloc066 first066_hloc000
    first066_holo_dim first066_holo_nums first066_hentry000).trans
    (by decide +kernel)

theorem first066_column000 :
    rowColumnCheck integerGrams directData (first066Pair 66) 0 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 0)
    0 first066_decode000
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 0)
    23865452385123749400000000000 0 1 (13135302069803622023860130040 + (-37000754454927371423860130040))
    (by rfl) first066_norm000 first066_real000 first066_imag000
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 0)
      66 66 0 0 13135302069803622023860130040 (-37000754454927371423860130040)
      (first066_perms 66) (first066_perms 0) first066_hnum000 first066_knum000)
    (by decide +kernel)

private theorem first066_decode001 :
    directData.decodePair 67 = some (first066Pair 1) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[67]? = some (1,1)
  decide +kernel

private theorem first066_hxor001 :
    directData.pairXor (first066Pair 1) = 0 := by
  decide +kernel

private theorem first066_hloc001 :
    directData.holoLocations[pairNumber (first066Pair 1)]! = ⟨1,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry001 :
    IntegerQuarticData.holo0[4423]! = (-22596649537073965536140717760) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left001 :
    directData.orderedXor 66 1 = 56 := by
  decide +kernel

private theorem first066_mxor_right001 :
    directData.orderedXor 1 66 = 56 := by
  decide +kernel

private theorem first066_mloc_left001 :
    directData.mixedLocations[orderedPairNumber 66 1]! = ⟨11,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right001 :
    directData.mixedLocations[orderedPairNumber 1 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry001 :
    IntegerQuarticData.mixed3[198]! = (-1268802848049783863859282240) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum001 :
    integerGrams.Knum directData 66 1 1 66 = (-1268802848049783863859282240) := by
  exact (row_knum_of_queries integerGrams directData
    66 1 1 66 56 3 11 0 18 1 1 (-1268802848049783863859282240)
    IntegerQuarticData.mixed3 first066_mxor_left001 first066_mxor_right001
    first066_mixed_map056 first066_mloc_left001 first066_mloc_right001
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry001).trans
    (by decide +kernel)

private theorem first066_norm001 :
    normNumerator (first066Pair 66) (first066Pair 1) = 0 := by
  decide +kernel

private theorem first066_real001 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 1)).re = 1 := by
  decide +kernel

private theorem first066_imag001 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 1)).im = 0 := by
  decide +kernel

private theorem first066_hnum001 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 1) = (-22596649537073965536140717760) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 1) 0 0 66 1 67 1 1 (-22596649537073965536140717760)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor001 first066_holo_map first066_hloc066 first066_hloc001
    first066_holo_dim first066_holo_nums first066_hentry001).trans
    (by decide +kernel)

theorem first066_column001 :
    rowColumnCheck integerGrams directData (first066Pair 66) 67 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 1)
    67 first066_decode001
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 1)
    23865452385123749400000000000 0 1 ((-22596649537073965536140717760) + (-1268802848049783863859282240))
    (by rfl) first066_norm001 first066_real001 first066_imag001
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 1)
      66 66 1 1 (-22596649537073965536140717760) (-1268802848049783863859282240)
      (first066_perms 66) (first066_perms 1) first066_hnum001 first066_knum001)
    (by decide +kernel)

private theorem first066_decode002 :
    directData.decodePair 133 = some (first066Pair 2) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[133]? = some (2,2)
  decide +kernel

private theorem first066_hxor002 :
    directData.pairXor (first066Pair 2) = 0 := by
  decide +kernel

private theorem first066_hloc002 :
    directData.holoLocations[pairNumber (first066Pair 2)]! = ⟨2,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry002 :
    IntegerQuarticData.holo0[4424]! = (-22596649537073965536140717760) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left002 :
    directData.orderedXor 66 2 = 184 := by
  decide +kernel

private theorem first066_mxor_right002 :
    directData.orderedXor 2 66 = 184 := by
  decide +kernel

private theorem first066_mloc_left002 :
    directData.mixedLocations[orderedPairNumber 66 2]! = ⟨11,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right002 :
    directData.mixedLocations[orderedPairNumber 2 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry002 :
    IntegerQuarticData.mixed3[198]! = (-1268802848049783863859282240) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum002 :
    integerGrams.Knum directData 66 2 2 66 = (-1268802848049783863859282240) := by
  exact (row_knum_of_queries integerGrams directData
    66 2 2 66 184 3 11 0 18 1 1 (-1268802848049783863859282240)
    IntegerQuarticData.mixed3 first066_mxor_left002 first066_mxor_right002
    first066_mixed_map184 first066_mloc_left002 first066_mloc_right002
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry002).trans
    (by decide +kernel)

private theorem first066_norm002 :
    normNumerator (first066Pair 66) (first066Pair 2) = 0 := by
  decide +kernel

private theorem first066_real002 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 2)).re = 1 := by
  decide +kernel

private theorem first066_imag002 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 2)).im = 0 := by
  decide +kernel

private theorem first066_hnum002 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 2) = (-22596649537073965536140717760) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 2) 0 0 66 2 67 1 1 (-22596649537073965536140717760)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor002 first066_holo_map first066_hloc066 first066_hloc002
    first066_holo_dim first066_holo_nums first066_hentry002).trans
    (by decide +kernel)

theorem first066_column002 :
    rowColumnCheck integerGrams directData (first066Pair 66) 133 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 2)
    133 first066_decode002
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 2)
    23865452385123749400000000000 0 1 ((-22596649537073965536140717760) + (-1268802848049783863859282240))
    (by rfl) first066_norm002 first066_real002 first066_imag002
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 2)
      66 66 2 2 (-22596649537073965536140717760) (-1268802848049783863859282240)
      (first066_perms 66) (first066_perms 2) first066_hnum002 first066_knum002)
    (by decide +kernel)

private theorem first066_decode003 :
    directData.decodePair 198 = some (first066Pair 3) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[198]? = some (3,3)
  decide +kernel

private theorem first066_hxor003 :
    directData.pairXor (first066Pair 3) = 0 := by
  decide +kernel

private theorem first066_hloc003 :
    directData.holoLocations[pairNumber (first066Pair 3)]! = ⟨3,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry003 :
    IntegerQuarticData.holo0[4425]! = (-22596649537073965536140717760) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left003 :
    directData.orderedXor 66 3 = 176 := by
  decide +kernel

private theorem first066_mxor_right003 :
    directData.orderedXor 3 66 = 176 := by
  decide +kernel

private theorem first066_mloc_left003 :
    directData.mixedLocations[orderedPairNumber 66 3]! = ⟨11,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right003 :
    directData.mixedLocations[orderedPairNumber 3 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry003 :
    IntegerQuarticData.mixed3[198]! = (-1268802848049783863859282240) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum003 :
    integerGrams.Knum directData 66 3 3 66 = (-1268802848049783863859282240) := by
  exact (row_knum_of_queries integerGrams directData
    66 3 3 66 176 3 11 0 18 1 1 (-1268802848049783863859282240)
    IntegerQuarticData.mixed3 first066_mxor_left003 first066_mxor_right003
    first066_mixed_map176 first066_mloc_left003 first066_mloc_right003
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry003).trans
    (by decide +kernel)

private theorem first066_norm003 :
    normNumerator (first066Pair 66) (first066Pair 3) = 0 := by
  decide +kernel

private theorem first066_real003 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 3)).re = 1 := by
  decide +kernel

private theorem first066_imag003 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 3)).im = 0 := by
  decide +kernel

private theorem first066_hnum003 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 3) = (-22596649537073965536140717760) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 3) 0 0 66 3 67 1 1 (-22596649537073965536140717760)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor003 first066_holo_map first066_hloc066 first066_hloc003
    first066_holo_dim first066_holo_nums first066_hentry003).trans
    (by decide +kernel)

theorem first066_column003 :
    rowColumnCheck integerGrams directData (first066Pair 66) 198 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 3)
    198 first066_decode003
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 3)
    23865452385123749400000000000 0 1 ((-22596649537073965536140717760) + (-1268802848049783863859282240))
    (by rfl) first066_norm003 first066_real003 first066_imag003
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 3)
      66 66 3 3 (-22596649537073965536140717760) (-1268802848049783863859282240)
      (first066_perms 66) (first066_perms 3) first066_hnum003 first066_knum003)
    (by decide +kernel)

private theorem first066_decode004 :
    directData.decodePair 262 = some (first066Pair 4) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[262]? = some (4,4)
  decide +kernel

private theorem first066_hxor004 :
    directData.pairXor (first066Pair 4) = 0 := by
  decide +kernel

private theorem first066_hloc004 :
    directData.holoLocations[pairNumber (first066Pair 4)]! = ⟨4,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry004 :
    IntegerQuarticData.holo0[4426]! = (-22596649537073965536140717760) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left004 :
    directData.orderedXor 66 4 = 52 := by
  decide +kernel

private theorem first066_mxor_right004 :
    directData.orderedXor 4 66 = 52 := by
  decide +kernel

private theorem first066_mloc_left004 :
    directData.mixedLocations[orderedPairNumber 66 4]! = ⟨11,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right004 :
    directData.mixedLocations[orderedPairNumber 4 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry004 :
    IntegerQuarticData.mixed3[198]! = (-1268802848049783863859282240) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum004 :
    integerGrams.Knum directData 66 4 4 66 = (-1268802848049783863859282240) := by
  exact (row_knum_of_queries integerGrams directData
    66 4 4 66 52 3 11 0 18 1 1 (-1268802848049783863859282240)
    IntegerQuarticData.mixed3 first066_mxor_left004 first066_mxor_right004
    first066_mixed_map052 first066_mloc_left004 first066_mloc_right004
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry004).trans
    (by decide +kernel)

private theorem first066_norm004 :
    normNumerator (first066Pair 66) (first066Pair 4) = 0 := by
  decide +kernel

private theorem first066_real004 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 4)).re = 1 := by
  decide +kernel

private theorem first066_imag004 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 4)).im = 0 := by
  decide +kernel

private theorem first066_hnum004 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 4) = (-22596649537073965536140717760) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 4) 0 0 66 4 67 1 1 (-22596649537073965536140717760)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor004 first066_holo_map first066_hloc066 first066_hloc004
    first066_holo_dim first066_holo_nums first066_hentry004).trans
    (by decide +kernel)

theorem first066_column004 :
    rowColumnCheck integerGrams directData (first066Pair 66) 262 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 4)
    262 first066_decode004
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 4)
    23865452385123749400000000000 0 1 ((-22596649537073965536140717760) + (-1268802848049783863859282240))
    (by rfl) first066_norm004 first066_real004 first066_imag004
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 4)
      66 66 4 4 (-22596649537073965536140717760) (-1268802848049783863859282240)
      (first066_perms 66) (first066_perms 4) first066_hnum004 first066_knum004)
    (by decide +kernel)

private theorem first066_decode005 :
    directData.decodePair 325 = some (first066Pair 5) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[325]? = some (5,5)
  decide +kernel

private theorem first066_hxor005 :
    directData.pairXor (first066Pair 5) = 0 := by
  decide +kernel

private theorem first066_hloc005 :
    directData.holoLocations[pairNumber (first066Pair 5)]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry005 :
    IntegerQuarticData.holo0[4427]! = (-18787818484838928552478771320) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left005 :
    directData.orderedXor 66 5 = 60 := by
  decide +kernel

private theorem first066_mxor_right005 :
    directData.orderedXor 5 66 = 60 := by
  decide +kernel

private theorem first066_mloc_left005 :
    directData.mixedLocations[orderedPairNumber 66 5]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right005 :
    directData.mixedLocations[orderedPairNumber 5 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry005 :
    IntegerQuarticData.mixed4[30]! = (-5077633900284820847521228680) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum005 :
    integerGrams.Knum directData 66 5 5 66 = (-5077633900284820847521228680) := by
  exact (row_knum_of_queries integerGrams directData
    66 5 5 66 60 4 5 0 6 1 1 (-5077633900284820847521228680)
    IntegerQuarticData.mixed4 first066_mxor_left005 first066_mxor_right005
    first066_mixed_map060 first066_mloc_left005 first066_mloc_right005
    first066_mixed_dim4 first066_mixed_nums4 first066_mentry005).trans
    (by decide +kernel)

private theorem first066_norm005 :
    normNumerator (first066Pair 66) (first066Pair 5) = 0 := by
  decide +kernel

private theorem first066_real005 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 5)).re = 1 := by
  decide +kernel

private theorem first066_imag005 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 5)).im = 0 := by
  decide +kernel

private theorem first066_hnum005 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 5) = (-18787818484838928552478771320) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 5) 0 0 66 5 67 1 1 (-18787818484838928552478771320)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor005 first066_holo_map first066_hloc066 first066_hloc005
    first066_holo_dim first066_holo_nums first066_hentry005).trans
    (by decide +kernel)

theorem first066_column005 :
    rowColumnCheck integerGrams directData (first066Pair 66) 325 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 5)
    325 first066_decode005
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 5)
    23865452385123749400000000000 0 1 ((-18787818484838928552478771320) + (-5077633900284820847521228680))
    (by rfl) first066_norm005 first066_real005 first066_imag005
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 5)
      66 66 5 5 (-18787818484838928552478771320) (-5077633900284820847521228680)
      (first066_perms 66) (first066_perms 5) first066_hnum005 first066_knum005)
    (by decide +kernel)

private theorem first066_decode006 :
    directData.decodePair 387 = some (first066Pair 6) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[387]? = some (6,6)
  decide +kernel

private theorem first066_hxor006 :
    directData.pairXor (first066Pair 6) = 0 := by
  decide +kernel

private theorem first066_hloc006 :
    directData.holoLocations[pairNumber (first066Pair 6)]! = ⟨6,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry006 :
    IntegerQuarticData.holo0[4428]! = (-18787818484838928552478771320) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left006 :
    directData.orderedXor 66 6 = 188 := by
  decide +kernel

private theorem first066_mxor_right006 :
    directData.orderedXor 6 66 = 188 := by
  decide +kernel

private theorem first066_mloc_left006 :
    directData.mixedLocations[orderedPairNumber 66 6]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right006 :
    directData.mixedLocations[orderedPairNumber 6 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry006 :
    IntegerQuarticData.mixed4[30]! = (-5077633900284820847521228680) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum006 :
    integerGrams.Knum directData 66 6 6 66 = (-5077633900284820847521228680) := by
  exact (row_knum_of_queries integerGrams directData
    66 6 6 66 188 4 5 0 6 1 1 (-5077633900284820847521228680)
    IntegerQuarticData.mixed4 first066_mxor_left006 first066_mxor_right006
    first066_mixed_map188 first066_mloc_left006 first066_mloc_right006
    first066_mixed_dim4 first066_mixed_nums4 first066_mentry006).trans
    (by decide +kernel)

private theorem first066_norm006 :
    normNumerator (first066Pair 66) (first066Pair 6) = 0 := by
  decide +kernel

private theorem first066_real006 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 6)).re = 1 := by
  decide +kernel

private theorem first066_imag006 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 6)).im = 0 := by
  decide +kernel

private theorem first066_hnum006 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 6) = (-18787818484838928552478771320) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 6) 0 0 66 6 67 1 1 (-18787818484838928552478771320)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor006 first066_holo_map first066_hloc066 first066_hloc006
    first066_holo_dim first066_holo_nums first066_hentry006).trans
    (by decide +kernel)

theorem first066_column006 :
    rowColumnCheck integerGrams directData (first066Pair 66) 387 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 6)
    387 first066_decode006
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 6)
    23865452385123749400000000000 0 1 ((-18787818484838928552478771320) + (-5077633900284820847521228680))
    (by rfl) first066_norm006 first066_real006 first066_imag006
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 6)
      66 66 6 6 (-18787818484838928552478771320) (-5077633900284820847521228680)
      (first066_perms 66) (first066_perms 6) first066_hnum006 first066_knum006)
    (by decide +kernel)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
