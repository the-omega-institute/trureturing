/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First065/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First065/ColumnBatches/Batch000.coefficient_2275_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2275_0000 :
    rowColumnCheck integerGrams directData pair2275 0 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0000
      65 65 0 0 13135302069803622023860130040 (-37000754454927371423860130040)
      pair_query2275.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0000
        2275 0 0 0 65 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 0 0 65
        50 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query4355 ordered_query0065
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2275_0067 :
    rowColumnCheck integerGrams directData pair2275 67 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0067
      65 65 1 1 (-22596649537073965536140717760) (-1268802848049783863859282240)
      pair_query2275.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0067
        2275 67 0 0 65 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 1 1 65
        58 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4356 ordered_query0132
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2275_0133 :
    rowColumnCheck integerGrams directData pair2275 133 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0133
      65 65 2 2 (-22596649537073965536140717760) (-1268802848049783863859282240)
      pair_query2275.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0133
        2275 133 0 0 65 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 2 2 65
        186 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4357 ordered_query0199
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2275_0198 :
    rowColumnCheck integerGrams directData pair2275 198 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0198
      65 65 3 3 (-22596649537073965536140717760) (-1268802848049783863859282240)
      pair_query2275.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0198
        2275 198 0 0 65 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 3 3 65
        178 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4358 ordered_query0266
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2275_0262 :
    rowColumnCheck integerGrams directData pair2275 262 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0262
      65 65 4 4 (-22596649537073965536140717760) (-1268802848049783863859282240)
      pair_query2275.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0262
        2275 262 0 0 65 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 4 4 65
        54 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4359 ordered_query0333
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2275_0325 :
    rowColumnCheck integerGrams directData pair2275 325 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0325
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0325
      65 65 5 5 (-18787818484838928552478771320) (-5077633900284820847521228680)
      pair_query2275.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0325
        2275 325 0 0 65 5 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 5 5 65
        62 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4360 ordered_query0400
        mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2275_0387 :
    rowColumnCheck integerGrams directData pair2275 387 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0387
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0387
      65 65 6 6 (-18787818484838928552478771320) (-5077633900284820847521228680)
      pair_query2275.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0387
        2275 387 0 0 65 6 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 6 6 65
        190 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4361 ordered_query0467
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2275_0448 :
    rowColumnCheck integerGrams directData pair2275 448 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0448
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0448
      65 65 7 7 (-18787818484838928552478771320) (-5077633900284820847521228680)
      pair_query2275.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0448
        2275 448 0 0 65 7 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 7 7 65
        182 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4362 ordered_query0534
        mixed_map182 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2275_0508 :
    rowColumnCheck integerGrams directData pair2275 508 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0508
      65 65 8 8 (-22596649537073965536140717760) (-1268802848049783863859282240)
      pair_query2275.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0508
        2275 508 0 0 65 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 8 8 65
        118 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4363 ordered_query0601
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2275_0567 :
    rowColumnCheck integerGrams directData pair2275 567 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0567
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0567
      65 65 9 9 (-18787818484838928552478771320) (-5077633900284820847521228680)
      pair_query2275.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0567
        2275 567 0 0 65 9 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 9 9 65
        126 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4364 ordered_query0668
        mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2275_0625 :
    rowColumnCheck integerGrams directData pair2275 625 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0625
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0625
      65 65 10 10 (-18787818484838928552478771320) (-5077633900284820847521228680)
      pair_query2275.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0625
        2275 625 0 0 65 10 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 10 10 65
        254 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4365 ordered_query0735
        mixed_map254 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2275_0682 :
    rowColumnCheck integerGrams directData pair2275 682 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0682
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0682
      65 65 11 11 (-18787818484838928552478771320) (-5077633900284820847521228680)
      pair_query2275.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0682
        2275 682 0 0 65 11 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 11 11 65
        246 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4366 ordered_query0802
        mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2275_0738 :
    rowColumnCheck integerGrams directData pair2275 738 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0738
      65 65 12 12 (-22596649537073965536140717760) (-1268802848049783863859282240)
      pair_query2275.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0738
        2275 738 0 0 65 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 12 12 65
        114 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4367 ordered_query0869
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2275_0793 :
    rowColumnCheck integerGrams directData pair2275 793 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0793
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0793
      65 65 13 13 (-18787818484838928552478771320) (-5077633900284820847521228680)
      pair_query2275.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0793
        2275 793 0 0 65 13 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 13 13 65
        122 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4368 ordered_query0936
        mixed_map122 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2275_0847 :
    rowColumnCheck integerGrams directData pair2275 847 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0847
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0847
      65 65 14 14 (-18787818484838928552478771320) (-5077633900284820847521228680)
      pair_query2275.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0847
        2275 847 0 0 65 14 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 14 14 65
        250 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4369 ordered_query1003
        mixed_map250 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2275_0900 :
    rowColumnCheck integerGrams directData pair2275 900 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0900
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0900
      65 65 15 15 (-18787818484838928552478771320) (-5077633900284820847521228680)
      pair_query2275.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0900
        2275 900 0 0 65 15 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 15 15 65
        242 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4370 ordered_query1070
        mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2275_0952 :
    rowColumnCheck integerGrams directData pair2275 952 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair0952
      65 65 16 16 4303256926187669454648550998 19562195458936079945351449002
      pair_query2275.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair0952
        2275 952 0 0 65 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 16 16 65
        48 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4371 ordered_query1137
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2275_1003 :
    rowColumnCheck integerGrams directData pair2275 1003 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1003
      65 65 17 17 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1003
        2275 1003 0 0 65 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 17 17 65
        56 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4372 ordered_query1204
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1053 :
    rowColumnCheck integerGrams directData pair2275 1053 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1053
      65 65 18 18 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1053
        2275 1053 0 0 65 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 18 18 65
        184 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4373 ordered_query1271
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1102 :
    rowColumnCheck integerGrams directData pair2275 1102 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1102
      65 65 19 19 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1102
        2275 1102 0 0 65 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 19 19 65
        176 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4374 ordered_query1338
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1150 :
    rowColumnCheck integerGrams directData pair2275 1150 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1150
      65 65 20 20 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1150
        2275 1150 0 0 65 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 20 20 65
        52 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4375 ordered_query1405
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1197 :
    rowColumnCheck integerGrams directData pair2275 1197 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1197
      65 65 21 21 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1197
        2275 1197 0 0 65 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 21 21 65
        116 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4376 ordered_query1472
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1243 :
    rowColumnCheck integerGrams directData pair2275 1243 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1243
      65 65 22 22 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1243
        2275 1243 0 0 65 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 22 22 65
        112 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4377 ordered_query1539
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1288 :
    rowColumnCheck integerGrams directData pair2275 1288 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1288
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1288
      65 65 23 23 (-16854584232044305223091208440) (-7010868153079444176908791560)
      pair_query2275.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1288
        2275 1288 0 0 65 23 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 23 65
        16 1 18 8 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4378 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0728 (by decide +kernel))
  · exact scalar065_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2275_1332 :
    rowColumnCheck integerGrams directData pair2275 1332 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1332
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1332
      65 65 24 24 (-10867230747734739837421549860) (-12998221637389009562578450140)
      pair_query2275.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1332
        2275 1332 0 0 65 24 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 24 65
        24 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4379 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2275_1375 :
    rowColumnCheck integerGrams directData pair2275 1375 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1375
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1375
      65 65 25 25 (-10867230747734739837421549860) (-12998221637389009562578450140)
      pair_query2275.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1375
        2275 1375 0 0 65 25 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 25 65
        152 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4380 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2275_1417 :
    rowColumnCheck integerGrams directData pair2275 1417 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1417
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1417
      65 65 26 26 (-10867230747734739837421549860) (-12998221637389009562578450140)
      pair_query2275.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1417
        2275 1417 0 0 65 26 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4381 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 26 65
        144 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4381 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2275_1458 :
    rowColumnCheck integerGrams directData pair2275 1458 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1458
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1458
      65 65 27 27 (-10867230747734739837421549860) (-12998221637389009562578450140)
      pair_query2275.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1458
        2275 1458 0 0 65 27 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 27 27 65
        20 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4382 ordered_query1874
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2275_1498 :
    rowColumnCheck integerGrams directData pair2275 1498 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1498
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1498
      65 65 28 28 (-10867230747734739837421549860) (-12998221637389009562578450140)
      pair_query2275.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1498
        2275 1498 0 0 65 28 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 28 28 65
        84 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4383 ordered_query1941
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2275_1537 :
    rowColumnCheck integerGrams directData pair2275 1537 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1537
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1537
      65 65 29 29 (-10867230747734739837421549860) (-12998221637389009562578450140)
      pair_query2275.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1537
        2275 1537 0 0 65 29 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 29 29 65
        80 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4384 ordered_query2008
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2275_1575 :
    rowColumnCheck integerGrams directData pair2275 1575 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1575
      65 65 30 30 4303256926187669454648550998 19562195458936079945351449002
      pair_query2275.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1575
        2275 1575 0 0 65 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 30 65
        18 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4385 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2275_1612 :
    rowColumnCheck integerGrams directData pair2275 1612 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1612
      65 65 31 31 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1612
        2275 1612 0 0 65 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 31 31 65
        26 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4386 ordered_query2142
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1648 :
    rowColumnCheck integerGrams directData pair2275 1648 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1648
      65 65 32 32 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1648
        2275 1648 0 0 65 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 32 32 65
        154 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4387 ordered_query2209
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1683 :
    rowColumnCheck integerGrams directData pair2275 1683 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1683
      65 65 33 33 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1683
        2275 1683 0 0 65 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 33 33 65
        146 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4388 ordered_query2276
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1717 :
    rowColumnCheck integerGrams directData pair2275 1717 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1717
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1717
      65 65 34 34 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1717
        2275 1717 0 0 65 34 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 34 34 65
        22 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4389 ordered_query2343
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1750 :
    rowColumnCheck integerGrams directData pair2275 1750 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1750
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1750
      65 65 35 35 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1750
        2275 1750 0 0 65 35 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 35 35 65
        86 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4390 ordered_query2410
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2275_1782 :
    rowColumnCheck integerGrams directData pair2275 1782 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1782
      65 65 36 36 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1782
        2275 1782 0 0 65 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 36 36 65
        82 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4391 ordered_query2477
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1813 :
    rowColumnCheck integerGrams directData pair2275 1813 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1813
      65 65 37 37 4303256926187669454648550998 19562195458936079945351449002
      pair_query2275.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1813
        2275 1813 0 0 65 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 37 37 65
        51 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4392 ordered_query2544
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2275_1843 :
    rowColumnCheck integerGrams directData pair2275 1843 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1843
      65 65 38 38 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1843
        2275 1843 0 0 65 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 38 38 65
        59 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4393 ordered_query2611
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1872 :
    rowColumnCheck integerGrams directData pair2275 1872 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1872
      65 65 39 39 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1872
        2275 1872 0 0 65 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 39 39 65
        187 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4394 ordered_query2678
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1900 :
    rowColumnCheck integerGrams directData pair2275 1900 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1900
      65 65 40 40 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1900
        2275 1900 0 0 65 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 40 40 65
        179 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4395 ordered_query2745
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1927 :
    rowColumnCheck integerGrams directData pair2275 1927 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1927
      65 65 41 41 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1927
        2275 1927 0 0 65 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 41 41 65
        55 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4396 ordered_query2812
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1953 :
    rowColumnCheck integerGrams directData pair2275 1953 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1953
      65 65 42 42 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1953
        2275 1953 0 0 65 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 42 42 65
        119 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4397 ordered_query2879
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_1978 :
    rowColumnCheck integerGrams directData pair2275 1978 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair1978
      65 65 43 43 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair1978
        2275 1978 0 0 65 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 43 43 65
        115 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4398 ordered_query2946
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_2002 :
    rowColumnCheck integerGrams directData pair2275 2002 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2002
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2002
      65 65 44 44 39197107181384291342738126592 (-63062559566508040742738126592)
      pair_query2275.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2002
        2275 2002 0 0 65 44 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 44 44 65
        49 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4399 ordered_query3013
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2275_2025 :
    rowColumnCheck integerGrams directData pair2275 2025 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2025
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2025
      65 65 45 45 82559150183102409725700246840 (-58693697797978660325700246840)
      pair_query2275.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2025
        2275 2025 0 0 65 45 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4400 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 45 65
        17 1 38 28 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1548 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2275_2047 :
    rowColumnCheck integerGrams directData pair2275 2047 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2047
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2047
      65 65 46 46 39197107181384291342738126592 (-63062559566508040742738126592)
      pair_query2275.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2047
        2275 2047 0 0 65 46 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 46 65
        19 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4401 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2275_2068 :
    rowColumnCheck integerGrams directData pair2275 2068 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2068
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2068
      65 65 47 47 4303256926187669454648550998 19562195458936079945351449002
      pair_query2275.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2068
        2275 2068 0 0 65 47 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 47 47 65
        35 2 25 20 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4402 ordered_query3214
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2275_2088 :
    rowColumnCheck integerGrams directData pair2275 2088 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2088
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2088
      65 65 48 48 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2088
        2275 2088 0 0 65 48 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4403 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 48 48 65
        43 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4403 ordered_query3281
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_2107 :
    rowColumnCheck integerGrams directData pair2275 2107 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2107
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2107
      65 65 49 49 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2107
        2275 2107 0 0 65 49 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 49 49 65
        171 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4404 ordered_query3348
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_2125 :
    rowColumnCheck integerGrams directData pair2275 2125 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2125
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2125
      65 65 50 50 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2125
        2275 2125 0 0 65 50 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 50 50 65
        163 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4405 ordered_query3415
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_2142 :
    rowColumnCheck integerGrams directData pair2275 2142 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2142
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2142
      65 65 51 51 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2142
        2275 2142 0 0 65 51 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 51 51 65
        39 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4406 ordered_query3482
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_2158 :
    rowColumnCheck integerGrams directData pair2275 2158 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2158
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2158
      65 65 52 52 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2158
        2275 2158 0 0 65 52 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 52 52 65
        103 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4407 ordered_query3549
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_2173 :
    rowColumnCheck integerGrams directData pair2275 2173 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2173
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2173
      65 65 53 53 234991000459037721666828060 23630461384664711678333171940
      pair_query2275.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2173
        2275 2173 0 0 65 53 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 53 53 65
        99 3 17 14 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4408 ordered_query3616
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2275_2187 :
    rowColumnCheck integerGrams directData pair2275 2187 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2187
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2187
      65 65 54 54 39197107181384291342738126592 (-63062559566508040742738126592)
      pair_query2275.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2187
        2275 2187 0 0 65 54 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 54 54 65
        33 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4409 ordered_query3683
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2275_2200 :
    rowColumnCheck integerGrams directData pair2275 2200 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2200
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2200
      65 65 55 55 82559150183102409725700246840 (-58693697797978660325700246840)
      pair_query2275.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2200
        2275 2200 0 0 65 55 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 55 65
        1 1 38 28 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4410 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1548 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2275_2212 :
    rowColumnCheck integerGrams directData pair2275 2212 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2212
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2212
      65 65 56 56 39197107181384291342738126592 (-63062559566508040742738126592)
      pair_query2275.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2212
        2275 2212 0 0 65 56 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 56 65
        3 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query4411 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2275_2223 :
    rowColumnCheck integerGrams directData pair2275 2223 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2223
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2223
      65 65 57 57 (-16854584232044305223091208440) (-7010868153079444176908791560)
      pair_query2275.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2223
        2275 2223 0 0 65 57 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 57 65
        34 1 19 9 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4412 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0769 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2275_2233 :
    rowColumnCheck integerGrams directData pair2275 2233 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2233
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2233
      65 65 58 58 (-10867230747734739837421549860) (-12998221637389009562578450140)
      pair_query2275.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2233
        2275 2233 0 0 65 58 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 58 58 65
        42 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4413 ordered_query3951
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2275_2242 :
    rowColumnCheck integerGrams directData pair2275 2242 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2242
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2242
      65 65 59 59 (-10867230747734739837421549860) (-12998221637389009562578450140)
      pair_query2275.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2242
        2275 2242 0 0 65 59 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 59 59 65
        170 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4414 ordered_query4018
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2275_2250 :
    rowColumnCheck integerGrams directData pair2275 2250 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2250
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2250
      65 65 60 60 (-10867230747734739837421549860) (-12998221637389009562578450140)
      pair_query2275.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2250
        2275 2250 0 0 65 60 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 60 60 65
        162 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4415 ordered_query4085
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2275_2257 :
    rowColumnCheck integerGrams directData pair2275 2257 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2257
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2257
      65 65 61 61 (-10867230747734739837421549860) (-12998221637389009562578450140)
      pair_query2275.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2257
        2275 2257 0 0 65 61 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 61 61 65
        38 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4416 ordered_query4152
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2275_2263 :
    rowColumnCheck integerGrams directData pair2275 2263 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2263
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2263
      65 65 62 62 (-10867230747734739837421549860) (-12998221637389009562578450140)
      pair_query2275.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2263
        2275 2263 0 0 65 62 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 62 62 65
        102 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4417 ordered_query4219
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2275_2268 :
    rowColumnCheck integerGrams directData pair2275 2268 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2268
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2268
      65 65 63 63 (-10867230747734739837421549860) (-12998221637389009562578450140)
      pair_query2275.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2268
        2275 2268 0 0 65 63 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 63 63 65
        98 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4418 ordered_query4286
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2275_2272 :
    rowColumnCheck integerGrams directData pair2275 2272 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2272
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2272
      65 65 64 64 82559150183102409725700246840 (-58693697797978660325700246840)
      pair_query2275.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2272
        2275 2272 0 0 65 64 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 64 65
        32 1 29 39 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4419 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2275_2275 :
    rowColumnCheck integerGrams directData pair2275 2275 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2275
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2275
      65 65 65 65 128695636848020381690104523970 38362529847845864109895476030
      pair_query2275.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2275
        2275 2275 0 0 65 65 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 65 65
        0 0 65 65 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4420 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2275_2277 :
    rowColumnCheck integerGrams directData pair2275 2277 = true := by
  apply row_decoded_column integerGrams directData pair2275 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2275 pair2277
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2275 pair2277
      65 65 66 66 82559150183102409725700246840 (-58693697797978660325700246840)
      pair_query2275.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2275 pair2277
        2275 2277 0 0 65 66 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2275 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 66 65
        2 1 29 39 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query4421 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1199 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2276_0016 :
    rowColumnCheck integerGrams directData pair2276 16 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair0016
    16 pair_query0016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair0016
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair0016
      65 66 0 16 0
      0 0 0 0
      pair_query2276.permutations pair_query0016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair0016
        2276 16 2 1 19 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query0016
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 0 16 66
        50 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4355 ordered_query1138
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 16 0 66
        48 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4371 ordered_query0066
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 0 16 65
        48 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4422 ordered_query1137
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 16 0 65
        50 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4438 ordered_query0065
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2276_0083 :
    rowColumnCheck integerGrams directData pair2276 83 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair0083
    83 pair_query0083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair0083
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair0083
      65 66 1 17 0
      0 0 0 0
      pair_query2276.permutations pair_query0083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair0083
        2276 83 2 1 19 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query0083
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0381 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 1 17 66
        58 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4356 ordered_query1205
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 17 1 66
        56 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4372 ordered_query0133
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 1 17 65
        56 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4423 ordered_query1204
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 17 1 65
        58 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4439 ordered_query0132
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2276_0149 :
    rowColumnCheck integerGrams directData pair2276 149 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair0149
    149 pair_query0149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair0149
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair0149
      65 66 2 18 0
      0 0 0 0
      pair_query2276.permutations pair_query0149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair0149
        2276 149 2 1 19 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query0149
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 2 18 66
        186 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4357 ordered_query1272
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 18 2 66
        184 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4373 ordered_query0200
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 2 18 65
        184 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4424 ordered_query1271
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 18 2 65
        186 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4440 ordered_query0199
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2276_0214 :
    rowColumnCheck integerGrams directData pair2276 214 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair0214
    214 pair_query0214.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair0214
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair0214
      65 66 3 19 0
      0 0 0 0
      pair_query2276.permutations pair_query0214.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair0214
        2276 214 2 1 19 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query0214
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 3 19 66
        178 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4358 ordered_query1339
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 19 3 66
        176 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4374 ordered_query0267
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 3 19 65
        176 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4425 ordered_query1338
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 19 3 65
        178 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4441 ordered_query0266
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2276_0278 :
    rowColumnCheck integerGrams directData pair2276 278 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair0278
    278 pair_query0278.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair0278
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair0278
      65 66 4 20 0
      0 0 0 0
      pair_query2276.permutations pair_query0278.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair0278
        2276 278 2 1 19 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query0278
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 4 20 66
        54 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4359 ordered_query1406
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 20 4 66
        52 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4375 ordered_query0334
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 4 20 65
        52 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4426 ordered_query1405
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 20 4 65
        54 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4442 ordered_query0333
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2276_0521 :
    rowColumnCheck integerGrams directData pair2276 521 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair0521
    521 pair_query0521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair0521
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair0521
      65 66 8 21 0
      0 0 0 0
      pair_query2276.permutations pair_query0521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair0521
        2276 521 2 1 19 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query0521
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 8 21 66
        118 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4363 ordered_query1473
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 21 8 66
        116 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4376 ordered_query0602
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 8 21 65
        116 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4430 ordered_query1472
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 21 8 65
        118 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4443 ordered_query0601
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2276_0748 :
    rowColumnCheck integerGrams directData pair2276 748 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair0748
    748 pair_query0748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair0748
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair0748
      65 66 12 22 0
      0 0 0 0
      pair_query2276.permutations pair_query0748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair0748
        2276 748 2 1 19 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query0748
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 12 22 66
        114 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4367 ordered_query1540
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 22 12 66
        112 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4377 ordered_query0870
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 12 22 65
        112 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4434 ordered_query1539
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 22 12 65
        114 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4444 ordered_query0869
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2276_1295 :
    rowColumnCheck integerGrams directData pair2276 1295 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair1295
    1295 pair_query1295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair1295
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair1295
      65 66 23 30 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2276.permutations pair_query1295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair1295
        2276 1295 2 1 19 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query1295
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 30 66
        16 1 18 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4378 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 23 66
        18 2 18 8 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4385 ordered_query1607
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 23 30 65
        18 2 19 9 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4445 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 23 65
        16 1 19 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4452 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0768 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2276_1339 :
    rowColumnCheck integerGrams directData pair2276 1339 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair1339
    1339 pair_query1339.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair1339
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair1339
      65 66 24 31 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2276.permutations pair_query1339.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair1339
        2276 1339 2 1 19 11 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query1339
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 31 66
        24 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4379 ordered_query2143
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 31 24 66
        26 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4386 ordered_query1674
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 24 31 65
        26 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4446 ordered_query2142
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 31 24 65
        24 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4453 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2276_1382 :
    rowColumnCheck integerGrams directData pair2276 1382 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair1382
    1382 pair_query1382.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair1382
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair1382
      65 66 25 32 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2276.permutations pair_query1382.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair1382
        2276 1382 2 1 19 12 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query1382
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 32 66
        152 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4380 ordered_query2210
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 32 25 66
        154 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4387 ordered_query1741
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 25 32 65
        154 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4447 ordered_query2209
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 32 25 65
        152 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4454 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2276_1424 :
    rowColumnCheck integerGrams directData pair2276 1424 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair1424
    1424 pair_query1424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair1424
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair1424
      65 66 26 33 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2276.permutations pair_query1424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair1424
        2276 1424 2 1 19 13 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query1424
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 33 66
        144 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4381 ordered_query2277
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 33 26 66
        146 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4388 ordered_query1808
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 26 33 65
        146 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4448 ordered_query2276
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 33 26 65
        144 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4455 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2276_1465 :
    rowColumnCheck integerGrams directData pair2276 1465 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair1465
    1465 pair_query1465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair1465
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair1465
      65 66 27 34 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2276.permutations pair_query1465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair1465
        2276 1465 2 1 19 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query1465
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 27 34 66
        20 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4382 ordered_query2344
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 34 27 66
        22 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4389 ordered_query1875
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 27 34 65
        22 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4449 ordered_query2343
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 34 27 65
        20 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4456 ordered_query1874
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2276_1505 :
    rowColumnCheck integerGrams directData pair2276 1505 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair1505
    1505 pair_query1505.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair1505
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair1505
      65 66 28 35 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2276.permutations pair_query1505.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair1505
        2276 1505 2 1 19 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query1505
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 28 35 66
        84 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4383 ordered_query2411
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 35 28 66
        86 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4390 ordered_query1942
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 28 35 65
        86 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4450 ordered_query2410
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 35 28 65
        84 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4457 ordered_query1941
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2276_1544 :
    rowColumnCheck integerGrams directData pair2276 1544 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair1544
    1544 pair_query1544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair1544
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair1544
      65 66 29 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2276.permutations pair_query1544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair1544
        2276 1544 2 1 19 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query1544
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 29 36 66
        80 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4384 ordered_query2478
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 36 29 66
        82 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4391 ordered_query2009
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 29 36 65
        82 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4451 ordered_query2477
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 36 29 65
        80 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4458 ordered_query2008
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2276_1820 :
    rowColumnCheck integerGrams directData pair2276 1820 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair1820
    1820 pair_query1820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair1820
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair1820
      65 66 37 44 0
      0 0 0 0
      pair_query2276.permutations pair_query1820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair1820
        2276 1820 2 1 19 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query1820
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 37 44 66
        51 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4392 ordered_query3014
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 44 37 66
        49 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4399 ordered_query2545
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 37 44 65
        49 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4459 ordered_query3013
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 44 37 65
        51 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4466 ordered_query2544
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2276_2026 :
    rowColumnCheck integerGrams directData pair2276 2026 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair2026
    2026 pair_query2026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair2026
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair2026
      65 66 45 46 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2276.permutations pair_query2026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair2026
        2276 2026 2 1 19 17 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query2026
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 46 66
        17 1 38 29 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 45 66
        19 2 26 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4401 ordered_query3081
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 45 46 65
        19 2 27 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4467 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 45 65
        17 1 39 28 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1588 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2276_2075 :
    rowColumnCheck integerGrams directData pair2276 2075 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair2075
    2075 pair_query2075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair2075
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair2075
      65 66 47 54 0
      0 0 0 0
      pair_query2276.permutations pair_query2075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair2075
        2276 2075 2 1 19 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query2075
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 47 54 66
        35 2 25 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4402 ordered_query3684
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 54 47 66
        33 2 26 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4409 ordered_query3215
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 47 54 65
        33 2 25 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4469 ordered_query3683
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 54 47 65
        35 2 27 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4476 ordered_query3214
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2276_2201 :
    rowColumnCheck integerGrams directData pair2276 2201 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair2201
    2201 pair_query2201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair2201
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair2201
      65 66 55 56 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2276.permutations pair_query2201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair2201
        2276 2201 2 1 19 18 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query2201
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 56 66
        1 1 38 29 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 55 66
        3 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4411 ordered_query3751
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 55 56 65
        3 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4477 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 55 65
        1 1 39 28 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1588 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2276_2230 :
    rowColumnCheck integerGrams directData pair2276 2230 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair2230
    2230 pair_query2230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair2230
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair2230
      65 66 57 64 0
      0 0 0 0
      pair_query2276.permutations pair_query2230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair2230
        2276 2230 2 1 19 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query2230
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 64 66
        34 1 19 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4412 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0789 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 57 66
        32 1 29 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 64 65
        32 1 19 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4479 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0799 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 57 65
        34 1 39 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1569 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2276_2276 :
    rowColumnCheck integerGrams directData pair2276 2276 = true := by
  apply row_decoded_column integerGrams directData pair2276 pair2276
    2276 pair_query2276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2276 pair2276
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2276 pair2276
      65 66 65 66 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2276.permutations pair_query2276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2276 pair2276
        2276 2276 2 1 19 19 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2276 pair_query2276
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 66 66
        0 0 65 66 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 65 66
        2 1 29 29 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 66 65
        2 1 39 39 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 65 65
        0 0 66 65 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4487 (by decide +kernel))
  · exact scalar065_14

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
