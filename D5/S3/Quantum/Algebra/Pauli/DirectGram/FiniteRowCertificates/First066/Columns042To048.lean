/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns042To048
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite first066_column042 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns042To048.first066_column042
   digest: Exact first066_column042 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Source-only modular First066 proposal. Elaboration and kernel checking
have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
private theorem first066_decode042 :
    directData.decodePair 1953 = some (first066Pair 42) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1953]? = some (42,42)
  decide +kernel

private theorem first066_hxor042 :
    directData.pairXor (first066Pair 42) = 0 := by
  decide +kernel

private theorem first066_hloc042 :
    directData.holoLocations[pairNumber (first066Pair 42)]! = ⟨42,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry042 :
    IntegerQuarticData.holo0[4464]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left042 :
    directData.orderedXor 66 42 = 117 := by
  decide +kernel

private theorem first066_mxor_right042 :
    directData.orderedXor 42 66 = 117 := by
  decide +kernel

private theorem first066_mloc_left042 :
    directData.mixedLocations[orderedPairNumber 66 42]! = ⟨17,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right042 :
    directData.mixedLocations[orderedPairNumber 42 66]! = ⟨14,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry042 :
    IntegerQuarticData.mixed3[320]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum042 :
    integerGrams.Knum directData 66 42 42 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 42 42 66 117 3 17 14 18 (-1) (-1) 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left042 first066_mxor_right042
    first066_mixed_map117 first066_mloc_left042 first066_mloc_right042
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry042).trans
    (by decide +kernel)

private theorem first066_norm042 :
    normNumerator (first066Pair 66) (first066Pair 42) = 0 := by
  decide +kernel

private theorem first066_real042 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 42)).re = (-1) := by
  decide +kernel

private theorem first066_imag042 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 42)).im = 0 := by
  decide +kernel

private theorem first066_hnum042 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 42) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 42) 0 0 66 42 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor042 first066_holo_map first066_hloc066 first066_hloc042
    first066_holo_dim first066_holo_nums first066_hentry042).trans
    (by decide +kernel)

theorem first066_column042 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1953 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 42)
    1953 first066_decode042
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 42)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm042 first066_real042 first066_imag042
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 42)
      66 66 42 42 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 42) first066_hnum042 first066_knum042)
    (by decide +kernel)

private theorem first066_decode043 :
    directData.decodePair 1978 = some (first066Pair 43) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[1978]? = some (43,43)
  decide +kernel

private theorem first066_hxor043 :
    directData.pairXor (first066Pair 43) = 0 := by
  decide +kernel

private theorem first066_hloc043 :
    directData.holoLocations[pairNumber (first066Pair 43)]! = ⟨43,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry043 :
    IntegerQuarticData.holo0[4465]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left043 :
    directData.orderedXor 66 43 = 113 := by
  decide +kernel

private theorem first066_mxor_right043 :
    directData.orderedXor 43 66 = 113 := by
  decide +kernel

private theorem first066_mloc_left043 :
    directData.mixedLocations[orderedPairNumber 66 43]! = ⟨17,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right043 :
    directData.mixedLocations[orderedPairNumber 43 66]! = ⟨14,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry043 :
    IntegerQuarticData.mixed3[320]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum043 :
    integerGrams.Knum directData 66 43 43 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 43 43 66 113 3 17 14 18 (-1) (-1) 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left043 first066_mxor_right043
    first066_mixed_map113 first066_mloc_left043 first066_mloc_right043
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry043).trans
    (by decide +kernel)

private theorem first066_norm043 :
    normNumerator (first066Pair 66) (first066Pair 43) = 0 := by
  decide +kernel

private theorem first066_real043 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 43)).re = (-1) := by
  decide +kernel

private theorem first066_imag043 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 43)).im = 0 := by
  decide +kernel

private theorem first066_hnum043 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 43) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 43) 0 0 66 43 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor043 first066_holo_map first066_hloc066 first066_hloc043
    first066_holo_dim first066_holo_nums first066_hentry043).trans
    (by decide +kernel)

theorem first066_column043 :
    rowColumnCheck integerGrams directData (first066Pair 66) 1978 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 43)
    1978 first066_decode043
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 43)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm043 first066_real043 first066_imag043
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 43)
      66 66 43 43 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 43) first066_hnum043 first066_knum043)
    (by decide +kernel)

private theorem first066_decode044 :
    directData.decodePair 2002 = some (first066Pair 44) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2002]? = some (44,44)
  decide +kernel

private theorem first066_hxor044 :
    directData.pairXor (first066Pair 44) = 0 := by
  decide +kernel

private theorem first066_hloc044 :
    directData.holoLocations[pairNumber (first066Pair 44)]! = ⟨44,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry044 :
    IntegerQuarticData.holo0[4466]! = 39197107181384291342738126592 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left044 :
    directData.orderedXor 66 44 = 51 := by
  decide +kernel

private theorem first066_mxor_right044 :
    directData.orderedXor 44 66 = 51 := by
  decide +kernel

private theorem first066_mloc_left044 :
    directData.mixedLocations[orderedPairNumber 66 44]! = ⟨27,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right044 :
    directData.mixedLocations[orderedPairNumber 44 66]! = ⟨22,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry044 :
    IntegerQuarticData.mixed2[778]! = (-63062559566508040742738126592) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum044 :
    integerGrams.Knum directData 66 44 44 66 = (-63062559566508040742738126592) := by
  exact (row_knum_of_queries integerGrams directData
    66 44 44 66 51 2 27 22 28 1 1 (-63062559566508040742738126592)
    IntegerQuarticData.mixed2 first066_mxor_left044 first066_mxor_right044
    first066_mixed_map051 first066_mloc_left044 first066_mloc_right044
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry044).trans
    (by decide +kernel)

private theorem first066_norm044 :
    normNumerator (first066Pair 66) (first066Pair 44) = 0 := by
  decide +kernel

private theorem first066_real044 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 44)).re = 1 := by
  decide +kernel

private theorem first066_imag044 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 44)).im = 0 := by
  decide +kernel

private theorem first066_hnum044 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 44) = 39197107181384291342738126592 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 44) 0 0 66 44 67 1 1 39197107181384291342738126592
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor044 first066_holo_map first066_hloc066 first066_hloc044
    first066_holo_dim first066_holo_nums first066_hentry044).trans
    (by decide +kernel)

theorem first066_column044 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2002 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 44)
    2002 first066_decode044
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 44)
    23865452385123749400000000000 0 1 (39197107181384291342738126592 + (-63062559566508040742738126592))
    (by rfl) first066_norm044 first066_real044 first066_imag044
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 44)
      66 66 44 44 39197107181384291342738126592 (-63062559566508040742738126592)
      (first066_perms 66) (first066_perms 44) first066_hnum044 first066_knum044)
    (by decide +kernel)

private theorem first066_decode045 :
    directData.decodePair 2025 = some (first066Pair 45) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2025]? = some (45,45)
  decide +kernel

private theorem first066_hxor045 :
    directData.pairXor (first066Pair 45) = 0 := by
  decide +kernel

private theorem first066_hloc045 :
    directData.holoLocations[pairNumber (first066Pair 45)]! = ⟨45,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry045 :
    IntegerQuarticData.holo0[4467]! = 39197107181384291342738126592 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left045 :
    directData.orderedXor 66 45 = 19 := by
  decide +kernel

private theorem first066_mxor_right045 :
    directData.orderedXor 45 66 = 19 := by
  decide +kernel

private theorem first066_mloc_left045 :
    directData.mixedLocations[orderedPairNumber 66 45]! = ⟨27,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right045 :
    directData.mixedLocations[orderedPairNumber 45 66]! = ⟨22,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry045 :
    IntegerQuarticData.mixed2[778]! = (-63062559566508040742738126592) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum045 :
    integerGrams.Knum directData 66 45 45 66 = (-63062559566508040742738126592) := by
  exact (row_knum_of_queries integerGrams directData
    66 45 45 66 19 2 27 22 28 (-1) (-1) (-63062559566508040742738126592)
    IntegerQuarticData.mixed2 first066_mxor_left045 first066_mxor_right045
    first066_mixed_map019 first066_mloc_left045 first066_mloc_right045
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry045).trans
    (by decide +kernel)

private theorem first066_norm045 :
    normNumerator (first066Pair 66) (first066Pair 45) = 0 := by
  decide +kernel

private theorem first066_real045 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 45)).re = 1 := by
  decide +kernel

private theorem first066_imag045 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 45)).im = 0 := by
  decide +kernel

private theorem first066_hnum045 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 45) = 39197107181384291342738126592 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 45) 0 0 66 45 67 1 1 39197107181384291342738126592
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor045 first066_holo_map first066_hloc066 first066_hloc045
    first066_holo_dim first066_holo_nums first066_hentry045).trans
    (by decide +kernel)

theorem first066_column045 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2025 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 45)
    2025 first066_decode045
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 45)
    23865452385123749400000000000 0 1 (39197107181384291342738126592 + (-63062559566508040742738126592))
    (by rfl) first066_norm045 first066_real045 first066_imag045
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 45)
      66 66 45 45 39197107181384291342738126592 (-63062559566508040742738126592)
      (first066_perms 66) (first066_perms 45) first066_hnum045 first066_knum045)
    (by decide +kernel)

private theorem first066_decode046 :
    directData.decodePair 2047 = some (first066Pair 46) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2047]? = some (46,46)
  decide +kernel

private theorem first066_hxor046 :
    directData.pairXor (first066Pair 46) = 0 := by
  decide +kernel

private theorem first066_hloc046 :
    directData.holoLocations[pairNumber (first066Pair 46)]! = ⟨46,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry046 :
    IntegerQuarticData.holo0[4468]! = 82559150183102409725700246840 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left046 :
    directData.orderedXor 66 46 = 17 := by
  decide +kernel

private theorem first066_mxor_right046 :
    directData.orderedXor 46 66 = 17 := by
  decide +kernel

private theorem first066_mloc_left046 :
    directData.mixedLocations[orderedPairNumber 66 46]! = ⟨39,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right046 :
    directData.mixedLocations[orderedPairNumber 46 66]! = ⟨29,(-1)⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry046 :
    IntegerQuarticData.mixed1[1589]! = (-58693697797978660325700246840) := by
  apply row_array_entry_of_query
  unfold IntegerQuarticData.mixed1
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_knum046 :
    integerGrams.Knum directData 66 46 46 66 = (-58693697797978660325700246840) := by
  exact (row_knum_of_queries integerGrams directData
    66 46 46 66 17 1 39 29 40 (-1) (-1) (-58693697797978660325700246840)
    IntegerQuarticData.mixed1 first066_mxor_left046 first066_mxor_right046
    first066_mixed_map017 first066_mloc_left046 first066_mloc_right046
    first066_mixed_dim1 first066_mixed_nums1 first066_mentry046).trans
    (by decide +kernel)

private theorem first066_norm046 :
    normNumerator (first066Pair 66) (first066Pair 46) = 0 := by
  decide +kernel

private theorem first066_real046 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 46)).re = (-1) := by
  decide +kernel

private theorem first066_imag046 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 46)).im = 0 := by
  decide +kernel

private theorem first066_hnum046 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 46) = 82559150183102409725700246840 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 46) 0 0 66 46 67 1 1 82559150183102409725700246840
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor046 first066_holo_map first066_hloc066 first066_hloc046
    first066_holo_dim first066_holo_nums first066_hentry046).trans
    (by decide +kernel)

theorem first066_column046 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2047 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 46)
    2047 first066_decode046
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 46)
    23865452385123749400000000000 0 (-1) (82559150183102409725700246840 + (-58693697797978660325700246840))
    (by rfl) first066_norm046 first066_real046 first066_imag046
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 46)
      66 66 46 46 82559150183102409725700246840 (-58693697797978660325700246840)
      (first066_perms 66) (first066_perms 46) first066_hnum046 first066_knum046)
    (by decide +kernel)

private theorem first066_decode047 :
    directData.decodePair 2068 = some (first066Pair 47) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2068]? = some (47,47)
  decide +kernel

private theorem first066_hxor047 :
    directData.pairXor (first066Pair 47) = 0 := by
  decide +kernel

private theorem first066_hloc047 :
    directData.holoLocations[pairNumber (first066Pair 47)]! = ⟨47,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry047 :
    IntegerQuarticData.holo0[4469]! = 4303256926187669454648550998 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left047 :
    directData.orderedXor 66 47 = 33 := by
  decide +kernel

private theorem first066_mxor_right047 :
    directData.orderedXor 47 66 = 33 := by
  decide +kernel

private theorem first066_mloc_left047 :
    directData.mixedLocations[orderedPairNumber 66 47]! = ⟨25,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right047 :
    directData.mixedLocations[orderedPairNumber 47 66]! = ⟨20,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry047 :
    IntegerQuarticData.mixed2[720]! = 19562195458936079945351449002 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum047 :
    integerGrams.Knum directData 66 47 47 66 = 19562195458936079945351449002 := by
  exact (row_knum_of_queries integerGrams directData
    66 47 47 66 33 2 25 20 28 1 1 19562195458936079945351449002
    IntegerQuarticData.mixed2 first066_mxor_left047 first066_mxor_right047
    first066_mixed_map033 first066_mloc_left047 first066_mloc_right047
    first066_mixed_dim2 first066_mixed_nums2 first066_mentry047).trans
    (by decide +kernel)

private theorem first066_norm047 :
    normNumerator (first066Pair 66) (first066Pair 47) = 0 := by
  decide +kernel

private theorem first066_real047 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 47)).re = (-1) := by
  decide +kernel

private theorem first066_imag047 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 47)).im = 0 := by
  decide +kernel

private theorem first066_hnum047 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 47) = 4303256926187669454648550998 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 47) 0 0 66 47 67 1 1 4303256926187669454648550998
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor047 first066_holo_map first066_hloc066 first066_hloc047
    first066_holo_dim first066_holo_nums first066_hentry047).trans
    (by decide +kernel)

theorem first066_column047 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2068 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 47)
    2068 first066_decode047
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 47)
    23865452385123749400000000000 0 (-1) (4303256926187669454648550998 + 19562195458936079945351449002)
    (by rfl) first066_norm047 first066_real047 first066_imag047
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 47)
      66 66 47 47 4303256926187669454648550998 19562195458936079945351449002
      (first066_perms 66) (first066_perms 47) first066_hnum047 first066_knum047)
    (by decide +kernel)

private theorem first066_decode048 :
    directData.decodePair 2088 = some (first066Pair 48) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[2088]? = some (48,48)
  decide +kernel

private theorem first066_hxor048 :
    directData.pairXor (first066Pair 48) = 0 := by
  decide +kernel

private theorem first066_hloc048 :
    directData.holoLocations[pairNumber (first066Pair 48)]! = ⟨48,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry048 :
    IntegerQuarticData.holo0[4470]! = 234991000459037721666828060 := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left048 :
    directData.orderedXor 66 48 = 41 := by
  decide +kernel

private theorem first066_mxor_right048 :
    directData.orderedXor 48 66 = 41 := by
  decide +kernel

private theorem first066_mloc_left048 :
    directData.mixedLocations[orderedPairNumber 66 48]! = ⟨17,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right048 :
    directData.mixedLocations[orderedPairNumber 48 66]! = ⟨14,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry048 :
    IntegerQuarticData.mixed3[320]! = 23630461384664711678333171940 := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum048 :
    integerGrams.Knum directData 66 48 48 66 = 23630461384664711678333171940 := by
  exact (row_knum_of_queries integerGrams directData
    66 48 48 66 41 3 17 14 18 1 1 23630461384664711678333171940
    IntegerQuarticData.mixed3 first066_mxor_left048 first066_mxor_right048
    first066_mixed_map041 first066_mloc_left048 first066_mloc_right048
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry048).trans
    (by decide +kernel)

private theorem first066_norm048 :
    normNumerator (first066Pair 66) (first066Pair 48) = 0 := by
  decide +kernel

private theorem first066_real048 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 48)).re = (-1) := by
  decide +kernel

private theorem first066_imag048 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 48)).im = 0 := by
  decide +kernel

private theorem first066_hnum048 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 48) = 234991000459037721666828060 := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 48) 0 0 66 48 67 1 1 234991000459037721666828060
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor048 first066_holo_map first066_hloc066 first066_hloc048
    first066_holo_dim first066_holo_nums first066_hentry048).trans
    (by decide +kernel)

theorem first066_column048 :
    rowColumnCheck integerGrams directData (first066Pair 66) 2088 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 48)
    2088 first066_decode048
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 48)
    23865452385123749400000000000 0 (-1) (234991000459037721666828060 + 23630461384664711678333171940)
    (by rfl) first066_norm048 first066_real048 first066_imag048
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 48)
      66 66 48 48 234991000459037721666828060 23630461384664711678333171940
      (first066_perms 66) (first066_perms 48) first066_hnum048 first066_knum048)
    (by decide +kernel)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
