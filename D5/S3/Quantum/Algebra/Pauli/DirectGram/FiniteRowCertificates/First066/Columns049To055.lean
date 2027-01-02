/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns049To055
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite first066_column049 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns049To055.first066_column049
   digest: Exact first066_column049 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Source-only modular First066 proposal. Elaboration and kernel checking
have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
private theorem first066_decode049 :
    directData.decodePair 2107 = some (first066Pair 49) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2107]? = some (49,49)
  decide +kernel

private theorem first066_hxor049 :
    directData.pairXor (first066Pair 49) = 0 := by
  decide +kernel

private theorem first066_hloc049 :
    directData.holoLocations[pairNumber (first066Pair 49)]! = ⟨49,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry049 :
    IntegerQuarticData.holo0[4471]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left049 :
    directData.orderedXor 66 49 = 169 := by
  decide +kernel

private theorem first066_mxor_right049 :
    directData.orderedXor 49 66 = 169 := by
  decide +kernel

private theorem first066_mloc_left049 :
    directData.mixedLocations[orderedPairNumber 66 49]! = ⟨17,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right049 :
    directData.mixedLocations[orderedPairNumber 49 66]! = ⟨14,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry049 :
    IntegerQuarticData.mixed3[320]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum049 :
    integerGrams.Knum directData 66 49 49 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 49 49 66 169 3 17 14 18 1 1 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left049 first066_mxor_right049
    first066_mixed_map169 first066_mloc_left049 first066_mloc_right049
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry049).trans
    (by decide +kernel)

private theorem first066_norm049 :
    normNumerator (first066Pair 66) (first066Pair 49) = 0 := by
  decide +kernel

private theorem first066_real049 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 49)).re = (-1) := by
  decide +kernel

private theorem first066_imag049 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 49)).im = 0 := by
  decide +kernel

private theorem first066_hnum049 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 49) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 49) 0 0 66 49 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor049 first066_holo_map first066_hloc066 first066_hloc049
    first066_holo_dim first066_holo_nums first066_hentry049).trans
    (by decide +kernel)

theorem first066_column049 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2107 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 49)
    2107 first066_decode049
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 49)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm049 first066_real049 first066_imag049
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 49)
      66 66 49 49 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 49) first066_hnum049 first066_knum049)
    (by decide +kernel)

private theorem first066_decode050 :
    directData.decodePair 2125 = some (first066Pair 50) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2125]? = some (50,50)
  decide +kernel

private theorem first066_hxor050 :
    directData.pairXor (first066Pair 50) = 0 := by
  decide +kernel

private theorem first066_hloc050 :
    directData.holoLocations[pairNumber (first066Pair 50)]! = ⟨50,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry050 :
    IntegerQuarticData.holo0[4472]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left050 :
    directData.orderedXor 66 50 = 161 := by
  decide +kernel

private theorem first066_mxor_right050 :
    directData.orderedXor 50 66 = 161 := by
  decide +kernel

private theorem first066_mloc_left050 :
    directData.mixedLocations[orderedPairNumber 66 50]! = ⟨17,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right050 :
    directData.mixedLocations[orderedPairNumber 50 66]! = ⟨14,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry050 :
    IntegerQuarticData.mixed3[320]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum050 :
    integerGrams.Knum directData 66 50 50 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 50 50 66 161 3 17 14 18 1 1 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left050 first066_mxor_right050
    first066_mixed_map161 first066_mloc_left050 first066_mloc_right050
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry050).trans
    (by decide +kernel)

private theorem first066_norm050 :
    normNumerator (first066Pair 66) (first066Pair 50) = 0 := by
  decide +kernel

private theorem first066_real050 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 50)).re = (-1) := by
  decide +kernel

private theorem first066_imag050 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 50)).im = 0 := by
  decide +kernel

private theorem first066_hnum050 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 50) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 50) 0 0 66 50 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor050 first066_holo_map first066_hloc066 first066_hloc050
    first066_holo_dim first066_holo_nums first066_hentry050).trans
    (by decide +kernel)

theorem first066_column050 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2125 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 50)
    2125 first066_decode050
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 50)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm050 first066_real050 first066_imag050
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 50)
      66 66 50 50 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 50) first066_hnum050 first066_knum050)
    (by decide +kernel)

private theorem first066_decode051 :
    directData.decodePair 2142 = some (first066Pair 51) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2142]? = some (51,51)
  decide +kernel

private theorem first066_hxor051 :
    directData.pairXor (first066Pair 51) = 0 := by
  decide +kernel

private theorem first066_hloc051 :
    directData.holoLocations[pairNumber (first066Pair 51)]! = ⟨51,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry051 :
    IntegerQuarticData.holo0[4473]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left051 :
    directData.orderedXor 66 51 = 37 := by
  decide +kernel

private theorem first066_mxor_right051 :
    directData.orderedXor 51 66 = 37 := by
  decide +kernel

private theorem first066_mloc_left051 :
    directData.mixedLocations[orderedPairNumber 66 51]! = ⟨17,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right051 :
    directData.mixedLocations[orderedPairNumber 51 66]! = ⟨14,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry051 :
    IntegerQuarticData.mixed3[320]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum051 :
    integerGrams.Knum directData 66 51 51 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 51 51 66 37 3 17 14 18 1 1 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left051 first066_mxor_right051
    first066_mixed_map037 first066_mloc_left051 first066_mloc_right051
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry051).trans
    (by decide +kernel)

private theorem first066_norm051 :
    normNumerator (first066Pair 66) (first066Pair 51) = 0 := by
  decide +kernel

private theorem first066_real051 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 51)).re = (-1) := by
  decide +kernel

private theorem first066_imag051 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 51)).im = 0 := by
  decide +kernel

private theorem first066_hnum051 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 51) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 51) 0 0 66 51 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor051 first066_holo_map first066_hloc066 first066_hloc051
    first066_holo_dim first066_holo_nums first066_hentry051).trans
    (by decide +kernel)

theorem first066_column051 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2142 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 51)
    2142 first066_decode051
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 51)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm051 first066_real051 first066_imag051
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 51)
      66 66 51 51 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 51) first066_hnum051 first066_knum051)
    (by decide +kernel)

private theorem first066_decode052 :
    directData.decodePair 2158 = some (first066Pair 52) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2158]? = some (52,52)
  decide +kernel

private theorem first066_hxor052 :
    directData.pairXor (first066Pair 52) = 0 := by
  decide +kernel

private theorem first066_hloc052 :
    directData.holoLocations[pairNumber (first066Pair 52)]! = ⟨52,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry052 :
    IntegerQuarticData.holo0[4474]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left052 :
    directData.orderedXor 66 52 = 101 := by
  decide +kernel

private theorem first066_mxor_right052 :
    directData.orderedXor 52 66 = 101 := by
  decide +kernel

private theorem first066_mloc_left052 :
    directData.mixedLocations[orderedPairNumber 66 52]! = ⟨17,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right052 :
    directData.mixedLocations[orderedPairNumber 52 66]! = ⟨14,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry052 :
    IntegerQuarticData.mixed3[320]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum052 :
    integerGrams.Knum directData 66 52 52 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 52 52 66 101 3 17 14 18 1 1 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left052 first066_mxor_right052
    first066_mixed_map101 first066_mloc_left052 first066_mloc_right052
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry052).trans
    (by decide +kernel)

private theorem first066_norm052 :
    normNumerator (first066Pair 66) (first066Pair 52) = 0 := by
  decide +kernel

private theorem first066_real052 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 52)).re = (-1) := by
  decide +kernel

private theorem first066_imag052 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 52)).im = 0 := by
  decide +kernel

private theorem first066_hnum052 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 52) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 52) 0 0 66 52 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor052 first066_holo_map first066_hloc066 first066_hloc052
    first066_holo_dim first066_holo_nums first066_hentry052).trans
    (by decide +kernel)

theorem first066_column052 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2158 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 52)
    2158 first066_decode052
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 52)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm052 first066_real052 first066_imag052
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 52)
      66 66 52 52 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 52) first066_hnum052 first066_knum052)
    (by decide +kernel)

private theorem first066_decode053 :
    directData.decodePair 2173 = some (first066Pair 53) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2173]? = some (53,53)
  decide +kernel

private theorem first066_hxor053 :
    directData.pairXor (first066Pair 53) = 0 := by
  decide +kernel

private theorem first066_hloc053 :
    directData.holoLocations[pairNumber (first066Pair 53)]! = ⟨53,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry053 :
    IntegerQuarticData.holo0[4475]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left053 :
    directData.orderedXor 66 53 = 97 := by
  decide +kernel

private theorem first066_mxor_right053 :
    directData.orderedXor 53 66 = 97 := by
  decide +kernel

private theorem first066_mloc_left053 :
    directData.mixedLocations[orderedPairNumber 66 53]! = ⟨17,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right053 :
    directData.mixedLocations[orderedPairNumber 53 66]! = ⟨14,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry053 :
    IntegerQuarticData.mixed3[320]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum053 :
    integerGrams.Knum directData 66 53 53 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 53 53 66 97 3 17 14 18 1 1 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left053 first066_mxor_right053
    first066_mixed_map097 first066_mloc_left053 first066_mloc_right053
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry053).trans
    (by decide +kernel)

private theorem first066_norm053 :
    normNumerator (first066Pair 66) (first066Pair 53) = 0 := by
  decide +kernel

private theorem first066_real053 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 53)).re = (-1) := by
  decide +kernel

private theorem first066_imag053 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 53)).im = 0 := by
  decide +kernel

private theorem first066_hnum053 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 53) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 53) 0 0 66 53 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor053 first066_holo_map first066_hloc066 first066_hloc053
    first066_holo_dim first066_holo_nums first066_hentry053).trans
    (by decide +kernel)

theorem first066_column053 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2173 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 53)
    2173 first066_decode053
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 53)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm053 first066_real053 first066_imag053
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 53)
      66 66 53 53 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 53) first066_hnum053 first066_knum053)
    (by decide +kernel)

private theorem first066_decode054 :
    directData.decodePair 2187 = some (first066Pair 54) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2187]? = some (54,54)
  decide +kernel

private theorem first066_hxor054 :
    directData.pairXor (first066Pair 54) = 0 := by
  decide +kernel

private theorem first066_hloc054 :
    directData.holoLocations[pairNumber (first066Pair 54)]! = ⟨54,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry054 :
    IntegerQuarticData.holo0[4476]! = 39197107181384291342738126592 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left054 :
    directData.orderedXor 66 54 = 35 := by
  decide +kernel

private theorem first066_mxor_right054 :
    directData.orderedXor 54 66 = 35 := by
  decide +kernel

private theorem first066_mloc_left054 :
    directData.mixedLocations[orderedPairNumber 66 54]! = ⟨27,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right054 :
    directData.mixedLocations[orderedPairNumber 54 66]! = ⟨22,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry054 :
    IntegerQuarticData.mixed2[778]! = (-63062559566508040742738126592) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum054 :
    integerGrams.Knum directData 66 54 54 66 = (-63062559566508040742738126592) := by
  exact (row_knum_of_queries integerGrams directData
    66 54 54 66 35 2 27 22 28 (-1) (-1) (-63062559566508040742738126592)
    IntegerQuarticData.mixed2 first066_mxor_left054 first066_mxor_right054
    first066_mixed_map035 first066_mloc_left054 first066_mloc_right054
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry054).trans
    (by decide +kernel)

private theorem first066_norm054 :
    normNumerator (first066Pair 66) (first066Pair 54) = 0 := by
  decide +kernel

private theorem first066_real054 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 54)).re = 1 := by
  decide +kernel

private theorem first066_imag054 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 54)).im = 0 := by
  decide +kernel

private theorem first066_hnum054 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 54) = 39197107181384291342738126592 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 54) 0 0 66 54 67 1 1 39197107181384291342738126592
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor054 first066_holo_map first066_hloc066 first066_hloc054
    first066_holo_dim first066_holo_nums first066_hentry054).trans
    (by decide +kernel)

theorem first066_column054 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2187 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 54)
    2187 first066_decode054
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 54)
    23865452385123749400000000000 0 1 (39197107181384291342738126592 + (-63062559566508040742738126592))
    (by rfl) first066_norm054 first066_real054 first066_imag054
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 54)
      66 66 54 54 39197107181384291342738126592 (-63062559566508040742738126592)
      (first066_perms 66) (first066_perms 54) first066_hnum054 first066_knum054)
    (by decide +kernel)

private theorem first066_decode055 :
    directData.decodePair 2200 = some (first066Pair 55) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2200]? = some (55,55)
  decide +kernel

private theorem first066_hxor055 :
    directData.pairXor (first066Pair 55) = 0 := by
  decide +kernel

private theorem first066_hloc055 :
    directData.holoLocations[pairNumber (first066Pair 55)]! = ⟨55,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry055 :
    IntegerQuarticData.holo0[4477]! = 39197107181384291342738126592 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left055 :
    directData.orderedXor 66 55 = 3 := by
  decide +kernel

private theorem first066_mxor_right055 :
    directData.orderedXor 55 66 = 3 := by
  decide +kernel

private theorem first066_mloc_left055 :
    directData.mixedLocations[orderedPairNumber 66 55]! = ⟨27,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right055 :
    directData.mixedLocations[orderedPairNumber 55 66]! = ⟨22,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry055 :
    IntegerQuarticData.mixed2[778]! = (-63062559566508040742738126592) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum055 :
    integerGrams.Knum directData 66 55 55 66 = (-63062559566508040742738126592) := by
  exact (row_knum_of_queries integerGrams directData
    66 55 55 66 3 2 27 22 28 1 1 (-63062559566508040742738126592)
    IntegerQuarticData.mixed2 first066_mxor_left055 first066_mxor_right055
    first066_mixed_map003 first066_mloc_left055 first066_mloc_right055
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry055).trans
    (by decide +kernel)

private theorem first066_norm055 :
    normNumerator (first066Pair 66) (first066Pair 55) = 0 := by
  decide +kernel

private theorem first066_real055 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 55)).re = 1 := by
  decide +kernel

private theorem first066_imag055 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 55)).im = 0 := by
  decide +kernel

private theorem first066_hnum055 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 55) = 39197107181384291342738126592 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 55) 0 0 66 55 67 1 1 39197107181384291342738126592
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor055 first066_holo_map first066_hloc066 first066_hloc055
    first066_holo_dim first066_holo_nums first066_hentry055).trans
    (by decide +kernel)

theorem first066_column055 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2200 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 55)
    2200 first066_decode055
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 55)
    23865452385123749400000000000 0 1 (39197107181384291342738126592 + (-63062559566508040742738126592))
    (by rfl) first066_norm055 first066_real055 first066_imag055
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 55)
      66 66 55 55 39197107181384291342738126592 (-63062559566508040742738126592)
      (first066_perms 66) (first066_perms 55) first066_hnum055 first066_knum055)
    (by decide +kernel)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
