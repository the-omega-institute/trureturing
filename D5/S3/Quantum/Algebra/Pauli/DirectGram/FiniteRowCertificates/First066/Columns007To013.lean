/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns007To013
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite first066_column007 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066/Columns007To013.first066_column007
   digest: Exact first066_column007 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Source-only modular First066 proposal. Elaboration and kernel checking
have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
private theorem first066_decode007 :
    directData.decodePair 448 = some (first066Pair 7) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[448]? = some (7,7)
  decide +kernel

private theorem first066_hxor007 :
    directData.pairXor (first066Pair 7) = 0 := by
  decide +kernel

private theorem first066_hloc007 :
    directData.holoLocations[pairNumber (first066Pair 7)]! = ⟨7,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry007 :
    IntegerQuarticData.holo0[4429]! = (-18787818484838928552478771320) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left007 :
    directData.orderedXor 66 7 = 180 := by
  decide +kernel

private theorem first066_mxor_right007 :
    directData.orderedXor 7 66 = 180 := by
  decide +kernel

private theorem first066_mloc_left007 :
    directData.mixedLocations[orderedPairNumber 66 7]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right007 :
    directData.mixedLocations[orderedPairNumber 7 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry007 :
    IntegerQuarticData.mixed4[30]! = (-5077633900284820847521228680) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum007 :
    integerGrams.Knum directData 66 7 7 66 = (-5077633900284820847521228680) := by
  exact (row_knum_of_queries integerGrams directData
    66 7 7 66 180 4 5 0 6 1 1 (-5077633900284820847521228680)
    IntegerQuarticData.mixed4 first066_mxor_left007 first066_mxor_right007
    first066_mixed_map180 first066_mloc_left007 first066_mloc_right007
    first066_mixed_dim4 first066_mixed_nums4 first066_mentry007).trans
    (by decide +kernel)

private theorem first066_norm007 :
    normNumerator (first066Pair 66) (first066Pair 7) = 0 := by
  decide +kernel

private theorem first066_real007 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 7)).re = 1 := by
  decide +kernel

private theorem first066_imag007 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 7)).im = 0 := by
  decide +kernel

private theorem first066_hnum007 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 7) = (-18787818484838928552478771320) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 7) 0 0 66 7 67 1 1 (-18787818484838928552478771320)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor007 first066_holo_map first066_hloc066 first066_hloc007
    first066_holo_dim first066_holo_nums first066_hentry007).trans
    (by decide +kernel)

theorem first066_column007 :
    rowColumnCheck integerGrams directData (first066Pair 66) 448 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 7)
    448 first066_decode007
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 7)
    23865452385123749400000000000 0 1 ((-18787818484838928552478771320) + (-5077633900284820847521228680))
    (by rfl) first066_norm007 first066_real007 first066_imag007
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 7)
      66 66 7 7 (-18787818484838928552478771320) (-5077633900284820847521228680)
      (first066_perms 66) (first066_perms 7) first066_hnum007 first066_knum007)
    (by decide +kernel)

private theorem first066_decode008 :
    directData.decodePair 508 = some (first066Pair 8) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[508]? = some (8,8)
  decide +kernel

private theorem first066_hxor008 :
    directData.pairXor (first066Pair 8) = 0 := by
  decide +kernel

private theorem first066_hloc008 :
    directData.holoLocations[pairNumber (first066Pair 8)]! = ⟨8,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry008 :
    IntegerQuarticData.holo0[4430]! = (-22596649537073965536140717760) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left008 :
    directData.orderedXor 66 8 = 116 := by
  decide +kernel

private theorem first066_mxor_right008 :
    directData.orderedXor 8 66 = 116 := by
  decide +kernel

private theorem first066_mloc_left008 :
    directData.mixedLocations[orderedPairNumber 66 8]! = ⟨11,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right008 :
    directData.mixedLocations[orderedPairNumber 8 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry008 :
    IntegerQuarticData.mixed3[198]! = (-1268802848049783863859282240) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum008 :
    integerGrams.Knum directData 66 8 8 66 = (-1268802848049783863859282240) := by
  exact (row_knum_of_queries integerGrams directData
    66 8 8 66 116 3 11 0 18 1 1 (-1268802848049783863859282240)
    IntegerQuarticData.mixed3 first066_mxor_left008 first066_mxor_right008
    first066_mixed_map116 first066_mloc_left008 first066_mloc_right008
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry008).trans
    (by decide +kernel)

private theorem first066_norm008 :
    normNumerator (first066Pair 66) (first066Pair 8) = 0 := by
  decide +kernel

private theorem first066_real008 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 8)).re = 1 := by
  decide +kernel

private theorem first066_imag008 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 8)).im = 0 := by
  decide +kernel

private theorem first066_hnum008 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 8) = (-22596649537073965536140717760) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 8) 0 0 66 8 67 1 1 (-22596649537073965536140717760)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor008 first066_holo_map first066_hloc066 first066_hloc008
    first066_holo_dim first066_holo_nums first066_hentry008).trans
    (by decide +kernel)

theorem first066_column008 :
    rowColumnCheck integerGrams directData (first066Pair 66) 508 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 8)
    508 first066_decode008
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 8)
    23865452385123749400000000000 0 1 ((-22596649537073965536140717760) + (-1268802848049783863859282240))
    (by rfl) first066_norm008 first066_real008 first066_imag008
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 8)
      66 66 8 8 (-22596649537073965536140717760) (-1268802848049783863859282240)
      (first066_perms 66) (first066_perms 8) first066_hnum008 first066_knum008)
    (by decide +kernel)

private theorem first066_decode009 :
    directData.decodePair 567 = some (first066Pair 9) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[567]? = some (9,9)
  decide +kernel

private theorem first066_hxor009 :
    directData.pairXor (first066Pair 9) = 0 := by
  decide +kernel

private theorem first066_hloc009 :
    directData.holoLocations[pairNumber (first066Pair 9)]! = ⟨9,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry009 :
    IntegerQuarticData.holo0[4431]! = (-18787818484838928552478771320) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left009 :
    directData.orderedXor 66 9 = 124 := by
  decide +kernel

private theorem first066_mxor_right009 :
    directData.orderedXor 9 66 = 124 := by
  decide +kernel

private theorem first066_mloc_left009 :
    directData.mixedLocations[orderedPairNumber 66 9]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right009 :
    directData.mixedLocations[orderedPairNumber 9 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry009 :
    IntegerQuarticData.mixed4[30]! = (-5077633900284820847521228680) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum009 :
    integerGrams.Knum directData 66 9 9 66 = (-5077633900284820847521228680) := by
  exact (row_knum_of_queries integerGrams directData
    66 9 9 66 124 4 5 0 6 1 1 (-5077633900284820847521228680)
    IntegerQuarticData.mixed4 first066_mxor_left009 first066_mxor_right009
    first066_mixed_map124 first066_mloc_left009 first066_mloc_right009
    first066_mixed_dim4 first066_mixed_nums4 first066_mentry009).trans
    (by decide +kernel)

private theorem first066_norm009 :
    normNumerator (first066Pair 66) (first066Pair 9) = 0 := by
  decide +kernel

private theorem first066_real009 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 9)).re = 1 := by
  decide +kernel

private theorem first066_imag009 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 9)).im = 0 := by
  decide +kernel

private theorem first066_hnum009 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 9) = (-18787818484838928552478771320) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 9) 0 0 66 9 67 1 1 (-18787818484838928552478771320)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor009 first066_holo_map first066_hloc066 first066_hloc009
    first066_holo_dim first066_holo_nums first066_hentry009).trans
    (by decide +kernel)

theorem first066_column009 :
    rowColumnCheck integerGrams directData (first066Pair 66) 567 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 9)
    567 first066_decode009
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 9)
    23865452385123749400000000000 0 1 ((-18787818484838928552478771320) + (-5077633900284820847521228680))
    (by rfl) first066_norm009 first066_real009 first066_imag009
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 9)
      66 66 9 9 (-18787818484838928552478771320) (-5077633900284820847521228680)
      (first066_perms 66) (first066_perms 9) first066_hnum009 first066_knum009)
    (by decide +kernel)

private theorem first066_decode010 :
    directData.decodePair 625 = some (first066Pair 10) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[625]? = some (10,10)
  decide +kernel

private theorem first066_hxor010 :
    directData.pairXor (first066Pair 10) = 0 := by
  decide +kernel

private theorem first066_hloc010 :
    directData.holoLocations[pairNumber (first066Pair 10)]! = ⟨10,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry010 :
    IntegerQuarticData.holo0[4432]! = (-18787818484838928552478771320) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left010 :
    directData.orderedXor 66 10 = 252 := by
  decide +kernel

private theorem first066_mxor_right010 :
    directData.orderedXor 10 66 = 252 := by
  decide +kernel

private theorem first066_mloc_left010 :
    directData.mixedLocations[orderedPairNumber 66 10]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right010 :
    directData.mixedLocations[orderedPairNumber 10 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry010 :
    IntegerQuarticData.mixed4[30]! = (-5077633900284820847521228680) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum010 :
    integerGrams.Knum directData 66 10 10 66 = (-5077633900284820847521228680) := by
  exact (row_knum_of_queries integerGrams directData
    66 10 10 66 252 4 5 0 6 1 1 (-5077633900284820847521228680)
    IntegerQuarticData.mixed4 first066_mxor_left010 first066_mxor_right010
    first066_mixed_map252 first066_mloc_left010 first066_mloc_right010
    first066_mixed_dim4 first066_mixed_nums4 first066_mentry010).trans
    (by decide +kernel)

private theorem first066_norm010 :
    normNumerator (first066Pair 66) (first066Pair 10) = 0 := by
  decide +kernel

private theorem first066_real010 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 10)).re = 1 := by
  decide +kernel

private theorem first066_imag010 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 10)).im = 0 := by
  decide +kernel

private theorem first066_hnum010 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 10) = (-18787818484838928552478771320) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 10) 0 0 66 10 67 1 1 (-18787818484838928552478771320)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor010 first066_holo_map first066_hloc066 first066_hloc010
    first066_holo_dim first066_holo_nums first066_hentry010).trans
    (by decide +kernel)

theorem first066_column010 :
    rowColumnCheck integerGrams directData (first066Pair 66) 625 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 10)
    625 first066_decode010
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 10)
    23865452385123749400000000000 0 1 ((-18787818484838928552478771320) + (-5077633900284820847521228680))
    (by rfl) first066_norm010 first066_real010 first066_imag010
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 10)
      66 66 10 10 (-18787818484838928552478771320) (-5077633900284820847521228680)
      (first066_perms 66) (first066_perms 10) first066_hnum010 first066_knum010)
    (by decide +kernel)

private theorem first066_decode011 :
    directData.decodePair 682 = some (first066Pair 11) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[682]? = some (11,11)
  decide +kernel

private theorem first066_hxor011 :
    directData.pairXor (first066Pair 11) = 0 := by
  decide +kernel

private theorem first066_hloc011 :
    directData.holoLocations[pairNumber (first066Pair 11)]! = ⟨11,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry011 :
    IntegerQuarticData.holo0[4433]! = (-18787818484838928552478771320) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left011 :
    directData.orderedXor 66 11 = 244 := by
  decide +kernel

private theorem first066_mxor_right011 :
    directData.orderedXor 11 66 = 244 := by
  decide +kernel

private theorem first066_mloc_left011 :
    directData.mixedLocations[orderedPairNumber 66 11]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right011 :
    directData.mixedLocations[orderedPairNumber 11 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry011 :
    IntegerQuarticData.mixed4[30]! = (-5077633900284820847521228680) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum011 :
    integerGrams.Knum directData 66 11 11 66 = (-5077633900284820847521228680) := by
  exact (row_knum_of_queries integerGrams directData
    66 11 11 66 244 4 5 0 6 1 1 (-5077633900284820847521228680)
    IntegerQuarticData.mixed4 first066_mxor_left011 first066_mxor_right011
    first066_mixed_map244 first066_mloc_left011 first066_mloc_right011
    first066_mixed_dim4 first066_mixed_nums4 first066_mentry011).trans
    (by decide +kernel)

private theorem first066_norm011 :
    normNumerator (first066Pair 66) (first066Pair 11) = 0 := by
  decide +kernel

private theorem first066_real011 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 11)).re = 1 := by
  decide +kernel

private theorem first066_imag011 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 11)).im = 0 := by
  decide +kernel

private theorem first066_hnum011 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 11) = (-18787818484838928552478771320) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 11) 0 0 66 11 67 1 1 (-18787818484838928552478771320)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor011 first066_holo_map first066_hloc066 first066_hloc011
    first066_holo_dim first066_holo_nums first066_hentry011).trans
    (by decide +kernel)

theorem first066_column011 :
    rowColumnCheck integerGrams directData (first066Pair 66) 682 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 11)
    682 first066_decode011
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 11)
    23865452385123749400000000000 0 1 ((-18787818484838928552478771320) + (-5077633900284820847521228680))
    (by rfl) first066_norm011 first066_real011 first066_imag011
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 11)
      66 66 11 11 (-18787818484838928552478771320) (-5077633900284820847521228680)
      (first066_perms 66) (first066_perms 11) first066_hnum011 first066_knum011)
    (by decide +kernel)

private theorem first066_decode012 :
    directData.decodePair 738 = some (first066Pair 12) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[738]? = some (12,12)
  decide +kernel

private theorem first066_hxor012 :
    directData.pairXor (first066Pair 12) = 0 := by
  decide +kernel

private theorem first066_hloc012 :
    directData.holoLocations[pairNumber (first066Pair 12)]! = ⟨12,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry012 :
    IntegerQuarticData.holo0[4434]! = (-22596649537073965536140717760) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left012 :
    directData.orderedXor 66 12 = 112 := by
  decide +kernel

private theorem first066_mxor_right012 :
    directData.orderedXor 12 66 = 112 := by
  decide +kernel

private theorem first066_mloc_left012 :
    directData.mixedLocations[orderedPairNumber 66 12]! = ⟨11,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right012 :
    directData.mixedLocations[orderedPairNumber 12 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry012 :
    IntegerQuarticData.mixed3[198]! = (-1268802848049783863859282240) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum012 :
    integerGrams.Knum directData 66 12 12 66 = (-1268802848049783863859282240) := by
  exact (row_knum_of_queries integerGrams directData
    66 12 12 66 112 3 11 0 18 1 1 (-1268802848049783863859282240)
    IntegerQuarticData.mixed3 first066_mxor_left012 first066_mxor_right012
    first066_mixed_map112 first066_mloc_left012 first066_mloc_right012
    first066_mixed_dim3 first066_mixed_nums3 first066_mentry012).trans
    (by decide +kernel)

private theorem first066_norm012 :
    normNumerator (first066Pair 66) (first066Pair 12) = 0 := by
  decide +kernel

private theorem first066_real012 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 12)).re = 1 := by
  decide +kernel

private theorem first066_imag012 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 12)).im = 0 := by
  decide +kernel

private theorem first066_hnum012 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 12) = (-22596649537073965536140717760) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 12) 0 0 66 12 67 1 1 (-22596649537073965536140717760)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor012 first066_holo_map first066_hloc066 first066_hloc012
    first066_holo_dim first066_holo_nums first066_hentry012).trans
    (by decide +kernel)

theorem first066_column012 :
    rowColumnCheck integerGrams directData (first066Pair 66) 738 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 12)
    738 first066_decode012
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 12)
    23865452385123749400000000000 0 1 ((-22596649537073965536140717760) + (-1268802848049783863859282240))
    (by rfl) first066_norm012 first066_real012 first066_imag012
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 12)
      66 66 12 12 (-22596649537073965536140717760) (-1268802848049783863859282240)
      (first066_perms 66) (first066_perms 12) first066_hnum012 first066_knum012)
    (by decide +kernel)

private theorem first066_decode013 :
    directData.decodePair 793 = some (first066Pair 13) := by
  apply row_decode_of_list_query
  change LiteralData.sortedPairs.toList[793]? = some (13,13)
  decide +kernel

private theorem first066_hxor013 :
    directData.pairXor (first066Pair 13) = 0 := by
  decide +kernel

private theorem first066_hloc013 :
    directData.holoLocations[pairNumber (first066Pair 13)]! = ⟨13,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_hentry013 :
    IntegerQuarticData.holo0[4435]! = (-18787818484838928552478771320) := by
  apply row_array_entry_of_query
  simp only [IntegerQuarticData.holo0, Array.getElem?_append,
    Array.size_append, first066_holo0_rows000_size, first066_holo0_rows032_size]
  unfold IntegerQuarticData.holo0Rows064
  simp only [Array.getElem?_append, Array.size_append]
  decide +kernel

private theorem first066_mxor_left013 :
    directData.orderedXor 66 13 = 120 := by
  decide +kernel

private theorem first066_mxor_right013 :
    directData.orderedXor 13 66 = 120 := by
  decide +kernel

private theorem first066_mloc_left013 :
    directData.mixedLocations[orderedPairNumber 66 13]! = ⟨5,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mloc_right013 :
    directData.mixedLocations[orderedPairNumber 13 66]! = ⟨0,1⟩ := by
  apply row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

private theorem first066_mentry013 :
    IntegerQuarticData.mixed4[30]! = (-5077633900284820847521228680) := by
  apply row_array_entry_of_list_query
  decide +kernel

private theorem first066_knum013 :
    integerGrams.Knum directData 66 13 13 66 = (-5077633900284820847521228680) := by
  exact (row_knum_of_queries integerGrams directData
    66 13 13 66 120 4 5 0 6 1 1 (-5077633900284820847521228680)
    IntegerQuarticData.mixed4 first066_mxor_left013 first066_mxor_right013
    first066_mixed_map120 first066_mloc_left013 first066_mloc_right013
    first066_mixed_dim4 first066_mixed_nums4 first066_mentry013).trans
    (by decide +kernel)

private theorem first066_norm013 :
    normNumerator (first066Pair 66) (first066Pair 13) = 0 := by
  decide +kernel

private theorem first066_real013 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 13)).re = 1 := by
  decide +kernel

private theorem first066_imag013 :
    (directData.quarticCoefficient (first066Pair 66) (first066Pair 13)).im = 0 := by
  decide +kernel

private theorem first066_hnum013 :
    integerGrams.Hnum directData (first066Pair 66) (first066Pair 13) = (-18787818484838928552478771320) := by
  exact (row_hnum_of_queries integerGrams directData
    (first066Pair 66) (first066Pair 13) 0 0 66 13 67 1 1 (-18787818484838928552478771320)
    IntegerQuarticData.holo0 first066_hxor066
    first066_hxor013 first066_holo_map first066_hloc066 first066_hloc013
    first066_holo_dim first066_holo_nums first066_hentry013).trans
    (by decide +kernel)

theorem first066_column013 :
    rowColumnCheck integerGrams directData (first066Pair 66) 793 = true := by
  apply row_decoded_column integerGrams directData (first066Pair 66) (first066Pair 13)
    793 first066_decode013
  exact row_coefficient_of_values integerGrams directData (first066Pair 66) (first066Pair 13)
    23865452385123749400000000000 0 1 ((-18787818484838928552478771320) + (-5077633900284820847521228680))
    (by rfl) first066_norm013 first066_real013 first066_imag013
    (row_gram_singleton_values integerGrams directData (first066Pair 66) (first066Pair 13)
      66 66 13 13 (-18787818484838928552478771320) (-5077633900284820847521228680)
      (first066_perms 66) (first066_perms 13) first066_hnum013 first066_knum013)
    (by decide +kernel)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.First066Data
