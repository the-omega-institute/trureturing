/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns014To020
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite first066_column014 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns014To020.first066_column014
   digest: Exact first066_column014 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Source-only modular First066 proposal. Elaboration and kernel checking
have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
private theorem first066_decode014 :
    directData.decodePair 847 = some (first066Pair 14) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[847]? = some (14,14)
  decide +kernel

private theorem first066_hxor014 :
    directData.pairXor (first066Pair 14) = 0 := by
  decide +kernel

private theorem first066_hloc014 :
    directData.holoLocations[pairNumber (first066Pair 14)]! = ⟨14,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry014 :
    IntegerQuarticData.holo0[4436]! = (-18787818484838928552478771320) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left014 :
    directData.orderedXor 66 14 = 248 := by
  decide +kernel

private theorem first066_mxor_right014 :
    directData.orderedXor 14 66 = 248 := by
  decide +kernel

private theorem first066_mloc_left014 :
    directData.mixedLocations[orderedPairNumber 66 14]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right014 :
    directData.mixedLocations[orderedPairNumber 14 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry014 :
    IntegerQuarticData.mixed4[30]! = (-5077633900284820847521228680) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum014 :
    integerGrams.Knum directData 66 14 14 66 = (-5077633900284820847521228680) := by
  exact (row_knum_of_queries integerGrams directData
    66 14 14 66 248 4 5 0 6 1 1 (-5077633900284820847521228680)
    IntegerQuarticData.mixed4 first066_mxor_left014 first066_mxor_right014
    first066_mixed_map248 first066_mloc_left014 first066_mloc_right014
    first066_mixed_dim4 first066_mixed_nums4 first066_mentry014).trans
    (by decide +kernel)

private theorem first066_norm014 :
    normNumerator (first066Pair 66) (first066Pair 14) = 0 := by
  decide +kernel

private theorem first066_real014 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 14)).re = 1 := by
  decide +kernel

private theorem first066_imag014 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 14)).im = 0 := by
  decide +kernel

private theorem first066_hnum014 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 14) = (-18787818484838928552478771320) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 14) 0 0 66 14 67 1 1 (-18787818484838928552478771320)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor014 first066_holo_map first066_hloc066 first066_hloc014
    first066_holo_dim first066_holo_nums first066_hentry014).trans
    (by decide +kernel)

theorem first066_column014 :
    rowColumnCheck integerGrams directData (first066Pair 66) 847 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 14)
    847 first066_decode014
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 14)
    23865452385123749400000000000 0 1 ((-18787818484838928552478771320) + (-5077633900284820847521228680))
    (by rfl) first066_norm014 first066_real014 first066_imag014
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 14)
      66 66 14 14 (-18787818484838928552478771320) (-5077633900284820847521228680)
      (first066_perms 66) (first066_perms 14) first066_hnum014 first066_knum014)
    (by decide +kernel)

private theorem first066_decode015 :
    directData.decodePair 900 = some (first066Pair 15) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[900]? = some (15,15)
  decide +kernel

private theorem first066_hxor015 :
    directData.pairXor (first066Pair 15) = 0 := by
  decide +kernel

private theorem first066_hloc015 :
    directData.holoLocations[pairNumber (first066Pair 15)]! = ⟨15,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry015 :
    IntegerQuarticData.holo0[4437]! = (-18787818484838928552478771320) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left015 :
    directData.orderedXor 66 15 = 240 := by
  decide +kernel

private theorem first066_mxor_right015 :
    directData.orderedXor 15 66 = 240 := by
  decide +kernel

private theorem first066_mloc_left015 :
    directData.mixedLocations[orderedPairNumber 66 15]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right015 :
    directData.mixedLocations[orderedPairNumber 15 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry015 :
    IntegerQuarticData.mixed4[30]! = (-5077633900284820847521228680) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum015 :
    integerGrams.Knum directData 66 15 15 66 = (-5077633900284820847521228680) := by
  exact (row_knum_of_queries integerGrams directData
    66 15 15 66 240 4 5 0 6 1 1 (-5077633900284820847521228680)
    IntegerQuarticData.mixed4 first066_mxor_left015 first066_mxor_right015
    first066_mixed_map240 first066_mloc_left015 first066_mloc_right015
    first066_mixed_dim4 first066_mixed_nums4 first066_mentry015).trans
    (by decide +kernel)

private theorem first066_norm015 :
    normNumerator (first066Pair 66) (first066Pair 15) = 0 := by
  decide +kernel

private theorem first066_real015 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 15)).re = 1 := by
  decide +kernel

private theorem first066_imag015 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 15)).im = 0 := by
  decide +kernel

private theorem first066_hnum015 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 15) = (-18787818484838928552478771320) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 15) 0 0 66 15 67 1 1 (-18787818484838928552478771320)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor015 first066_holo_map first066_hloc066 first066_hloc015
    first066_holo_dim first066_holo_nums first066_hentry015).trans
    (by decide +kernel)

theorem first066_column015 :
    rowColumnCheck integerGrams directData (first066Pair 66) 900 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 15)
    900 first066_decode015
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 15)
    23865452385123749400000000000 0 1 ((-18787818484838928552478771320) + (-5077633900284820847521228680))
    (by rfl) first066_norm015 first066_real015 first066_imag015
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 15)
      66 66 15 15 (-18787818484838928552478771320) (-5077633900284820847521228680)
      (first066_perms 66) (first066_perms 15) first066_hnum015 first066_knum015)
    (by decide +kernel)

private theorem first066_decode016 :
    directData.decodePair 952 = some (first066Pair 16) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[952]? = some (16,16)
  decide +kernel

private theorem first066_hxor016 :
    directData.pairXor (first066Pair 16) = 0 := by
  decide +kernel

private theorem first066_hloc016 :
    directData.holoLocations[pairNumber (first066Pair 16)]! = ⟨16,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry016 :
    IntegerQuarticData.holo0[4438]! = 4303256926187669454648550998 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left016 :
    directData.orderedXor 66 16 = 50 := by
  decide +kernel

private theorem first066_mxor_right016 :
    directData.orderedXor 16 66 = 50 := by
  decide +kernel

private theorem first066_mloc_left016 :
    directData.mixedLocations[orderedPairNumber 66 16]! = ⟨19,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right016 :
    directData.mixedLocations[orderedPairNumber 16 66]! = ⟨8,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry016 :
    IntegerQuarticData.mixed2[540]! = 19562195458936079945351449002 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum016 :
    integerGrams.Knum directData 66 16 16 66 = 19562195458936079945351449002 := by
  exact (row_knum_of_queries integerGrams directData
    66 16 16 66 50 2 19 8 28 (-1) (-1) 19562195458936079945351449002
    IntegerQuarticData.mixed2 first066_mxor_left016 first066_mxor_right016
    first066_mixed_map050 first066_mloc_left016 first066_mloc_right016
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry016).trans
    (by decide +kernel)

private theorem first066_norm016 :
    normNumerator (first066Pair 66) (first066Pair 16) = 0 := by
  decide +kernel

private theorem first066_real016 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 16)).re = (-1) := by
  decide +kernel

private theorem first066_imag016 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 16)).im = 0 := by
  decide +kernel

private theorem first066_hnum016 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 16) = 4303256926187669454648550998 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 16) 0 0 66 16 67 1 1 4303256926187669454648550998
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor016 first066_holo_map first066_hloc066 first066_hloc016
    first066_holo_dim first066_holo_nums first066_hentry016).trans
    (by decide +kernel)

theorem first066_column016 :
    rowColumnCheck integerGrams directData (first066Pair 66) 952 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 16)
    952 first066_decode016
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 16)
    23865452385123749400000000000 0 (-1) (4303256926187669454648550998 + 19562195458936079945351449002)
    (by rfl) first066_norm016 first066_real016 first066_imag016
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 16)
      66 66 16 16 4303256926187669454648550998 19562195458936079945351449002
      (first066_perms 66) (first066_perms 16) first066_hnum016 first066_knum016)
    (by decide +kernel)

private theorem first066_decode017 :
    directData.decodePair 1003 = some (first066Pair 17) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1003]? = some (17,17)
  decide +kernel

private theorem first066_hxor017 :
    directData.pairXor (first066Pair 17) = 0 := by
  decide +kernel

private theorem first066_hloc017 :
    directData.holoLocations[pairNumber (first066Pair 17)]! = ⟨17,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry017 :
    IntegerQuarticData.holo0[4439]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left017 :
    directData.orderedXor 66 17 = 58 := by
  decide +kernel

private theorem first066_mxor_right017 :
    directData.orderedXor 17 66 = 58 := by
  decide +kernel

private theorem first066_mloc_left017 :
    directData.mixedLocations[orderedPairNumber 66 17]! = ⟨13,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right017 :
    directData.mixedLocations[orderedPairNumber 17 66]! = ⟨5,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry017 :
    IntegerQuarticData.mixed3[239]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum017 :
    integerGrams.Knum directData 66 17 17 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 17 17 66 58 3 13 5 18 (-1) (-1) 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left017 first066_mxor_right017
    first066_mixed_map058 first066_mloc_left017 first066_mloc_right017
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry017).trans
    (by decide +kernel)

private theorem first066_norm017 :
    normNumerator (first066Pair 66) (first066Pair 17) = 0 := by
  decide +kernel

private theorem first066_real017 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 17)).re = (-1) := by
  decide +kernel

private theorem first066_imag017 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 17)).im = 0 := by
  decide +kernel

private theorem first066_hnum017 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 17) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 17) 0 0 66 17 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor017 first066_holo_map first066_hloc066 first066_hloc017
    first066_holo_dim first066_holo_nums first066_hentry017).trans
    (by decide +kernel)

theorem first066_column017 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1003 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 17)
    1003 first066_decode017
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 17)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm017 first066_real017 first066_imag017
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 17)
      66 66 17 17 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 17) first066_hnum017 first066_knum017)
    (by decide +kernel)

private theorem first066_decode018 :
    directData.decodePair 1053 = some (first066Pair 18) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1053]? = some (18,18)
  decide +kernel

private theorem first066_hxor018 :
    directData.pairXor (first066Pair 18) = 0 := by
  decide +kernel

private theorem first066_hloc018 :
    directData.holoLocations[pairNumber (first066Pair 18)]! = ⟨18,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry018 :
    IntegerQuarticData.holo0[4440]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left018 :
    directData.orderedXor 66 18 = 186 := by
  decide +kernel

private theorem first066_mxor_right018 :
    directData.orderedXor 18 66 = 186 := by
  decide +kernel

private theorem first066_mloc_left018 :
    directData.mixedLocations[orderedPairNumber 66 18]! = ⟨13,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right018 :
    directData.mixedLocations[orderedPairNumber 18 66]! = ⟨5,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry018 :
    IntegerQuarticData.mixed3[239]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum018 :
    integerGrams.Knum directData 66 18 18 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 18 18 66 186 3 13 5 18 (-1) (-1) 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left018 first066_mxor_right018
    first066_mixed_map186 first066_mloc_left018 first066_mloc_right018
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry018).trans
    (by decide +kernel)

private theorem first066_norm018 :
    normNumerator (first066Pair 66) (first066Pair 18) = 0 := by
  decide +kernel

private theorem first066_real018 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 18)).re = (-1) := by
  decide +kernel

private theorem first066_imag018 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 18)).im = 0 := by
  decide +kernel

private theorem first066_hnum018 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 18) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 18) 0 0 66 18 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor018 first066_holo_map first066_hloc066 first066_hloc018
    first066_holo_dim first066_holo_nums first066_hentry018).trans
    (by decide +kernel)

theorem first066_column018 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1053 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 18)
    1053 first066_decode018
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 18)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm018 first066_real018 first066_imag018
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 18)
      66 66 18 18 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 18) first066_hnum018 first066_knum018)
    (by decide +kernel)

private theorem first066_decode019 :
    directData.decodePair 1102 = some (first066Pair 19) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1102]? = some (19,19)
  decide +kernel

private theorem first066_hxor019 :
    directData.pairXor (first066Pair 19) = 0 := by
  decide +kernel

private theorem first066_hloc019 :
    directData.holoLocations[pairNumber (first066Pair 19)]! = ⟨19,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry019 :
    IntegerQuarticData.holo0[4441]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left019 :
    directData.orderedXor 66 19 = 178 := by
  decide +kernel

private theorem first066_mxor_right019 :
    directData.orderedXor 19 66 = 178 := by
  decide +kernel

private theorem first066_mloc_left019 :
    directData.mixedLocations[orderedPairNumber 66 19]! = ⟨13,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right019 :
    directData.mixedLocations[orderedPairNumber 19 66]! = ⟨5,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry019 :
    IntegerQuarticData.mixed3[239]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum019 :
    integerGrams.Knum directData 66 19 19 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 19 19 66 178 3 13 5 18 (-1) (-1) 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left019 first066_mxor_right019
    first066_mixed_map178 first066_mloc_left019 first066_mloc_right019
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry019).trans
    (by decide +kernel)

private theorem first066_norm019 :
    normNumerator (first066Pair 66) (first066Pair 19) = 0 := by
  decide +kernel

private theorem first066_real019 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 19)).re = (-1) := by
  decide +kernel

private theorem first066_imag019 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 19)).im = 0 := by
  decide +kernel

private theorem first066_hnum019 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 19) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 19) 0 0 66 19 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor019 first066_holo_map first066_hloc066 first066_hloc019
    first066_holo_dim first066_holo_nums first066_hentry019).trans
    (by decide +kernel)

theorem first066_column019 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1102 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 19)
    1102 first066_decode019
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 19)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm019 first066_real019 first066_imag019
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 19)
      66 66 19 19 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 19) first066_hnum019 first066_knum019)
    (by decide +kernel)

private theorem first066_decode020 :
    directData.decodePair 1150 = some (first066Pair 20) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1150]? = some (20,20)
  decide +kernel

private theorem first066_hxor020 :
    directData.pairXor (first066Pair 20) = 0 := by
  decide +kernel

private theorem first066_hloc020 :
    directData.holoLocations[pairNumber (first066Pair 20)]! = ⟨20,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry020 :
    IntegerQuarticData.holo0[4442]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left020 :
    directData.orderedXor 66 20 = 54 := by
  decide +kernel

private theorem first066_mxor_right020 :
    directData.orderedXor 20 66 = 54 := by
  decide +kernel

private theorem first066_mloc_left020 :
    directData.mixedLocations[orderedPairNumber 66 20]! = ⟨13,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right020 :
    directData.mixedLocations[orderedPairNumber 20 66]! = ⟨5,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry020 :
    IntegerQuarticData.mixed3[239]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum020 :
    integerGrams.Knum directData 66 20 20 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 20 20 66 54 3 13 5 18 (-1) (-1) 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left020 first066_mxor_right020
    first066_mixed_map054 first066_mloc_left020 first066_mloc_right020
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry020).trans
    (by decide +kernel)

private theorem first066_norm020 :
    normNumerator (first066Pair 66) (first066Pair 20) = 0 := by
  decide +kernel

private theorem first066_real020 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 20)).re = (-1) := by
  decide +kernel

private theorem first066_imag020 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 20)).im = 0 := by
  decide +kernel

private theorem first066_hnum020 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 20) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 20) 0 0 66 20 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor020 first066_holo_map first066_hloc066 first066_hloc020
    first066_holo_dim first066_holo_nums first066_hentry020).trans
    (by decide +kernel)

theorem first066_column020 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1150 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 20)
    1150 first066_decode020
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 20)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm020 first066_real020 first066_imag020
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 20)
      66 66 20 20 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 20) first066_hnum020 first066_knum020)
    (by decide +kernel)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
