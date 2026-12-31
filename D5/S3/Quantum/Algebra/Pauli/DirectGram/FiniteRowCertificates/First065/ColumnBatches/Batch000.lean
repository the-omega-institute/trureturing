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
