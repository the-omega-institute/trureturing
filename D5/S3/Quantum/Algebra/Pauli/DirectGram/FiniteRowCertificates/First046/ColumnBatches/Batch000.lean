/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First046/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First046/ColumnBatches/Batch000.coefficient_2047_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2047_0000 :
    rowColumnCheck integerGrams directData pair2047 0 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0000
      46 46 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2047.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0000
        2047 0 0 0 46 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 0 0 46
        33 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3082 ordered_query0046
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2047_0067 :
    rowColumnCheck integerGrams directData pair2047 67 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0067
      46 46 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2047.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0067
        2047 67 0 0 46 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 1 1 46
        41 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3083 ordered_query0113
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2047_0133 :
    rowColumnCheck integerGrams directData pair2047 133 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0133
      46 46 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2047.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0133
        2047 133 0 0 46 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 2 2 46
        169 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3084 ordered_query0180
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2047_0198 :
    rowColumnCheck integerGrams directData pair2047 198 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0198
      46 46 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2047.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0198
        2047 198 0 0 46 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 3 3 46
        161 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3085 ordered_query0247
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2047_0262 :
    rowColumnCheck integerGrams directData pair2047 262 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0262
      46 46 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2047.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0262
        2047 262 0 0 46 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 4 4 46
        37 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3086 ordered_query0314
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2047_0325 :
    rowColumnCheck integerGrams directData pair2047 325 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0325
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0325
      46 46 5 5 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2047.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0325
        2047 325 0 0 46 5 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 5 5 46
        45 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3087 ordered_query0381
        mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2047_0387 :
    rowColumnCheck integerGrams directData pair2047 387 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0387
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0387
      46 46 6 6 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2047.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0387
        2047 387 0 0 46 6 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 6 6 46
        173 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3088 ordered_query0448
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2047_0448 :
    rowColumnCheck integerGrams directData pair2047 448 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0448
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0448
      46 46 7 7 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2047.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0448
        2047 448 0 0 46 7 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 7 7 46
        165 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3089 ordered_query0515
        mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2047_0508 :
    rowColumnCheck integerGrams directData pair2047 508 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0508
      46 46 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2047.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0508
        2047 508 0 0 46 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 8 8 46
        101 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3090 ordered_query0582
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2047_0567 :
    rowColumnCheck integerGrams directData pair2047 567 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0567
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0567
      46 46 9 9 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2047.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0567
        2047 567 0 0 46 9 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 9 9 46
        109 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3091 ordered_query0649
        mixed_map109 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2047_0625 :
    rowColumnCheck integerGrams directData pair2047 625 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0625
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0625
      46 46 10 10 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2047.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0625
        2047 625 0 0 46 10 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 10 10 46
        237 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3092 ordered_query0716
        mixed_map237 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2047_0682 :
    rowColumnCheck integerGrams directData pair2047 682 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0682
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0682
      46 46 11 11 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2047.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0682
        2047 682 0 0 46 11 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 11 11 46
        229 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3093 ordered_query0783
        mixed_map229 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2047_0738 :
    rowColumnCheck integerGrams directData pair2047 738 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0738
      46 46 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2047.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0738
        2047 738 0 0 46 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 12 12 46
        97 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3094 ordered_query0850
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2047_0793 :
    rowColumnCheck integerGrams directData pair2047 793 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0793
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0793
      46 46 13 13 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2047.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0793
        2047 793 0 0 46 13 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 13 13 46
        105 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3095 ordered_query0917
        mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2047_0847 :
    rowColumnCheck integerGrams directData pair2047 847 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0847
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0847
      46 46 14 14 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2047.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0847
        2047 847 0 0 46 14 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 14 14 46
        233 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3096 ordered_query0984
        mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2047_0900 :
    rowColumnCheck integerGrams directData pair2047 900 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0900
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0900
      46 46 15 15 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2047.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0900
        2047 900 0 0 46 15 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 15 15 46
        225 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3097 ordered_query1051
        mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2047_0952 :
    rowColumnCheck integerGrams directData pair2047 952 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair0952
      46 46 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2047.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair0952
        2047 952 0 0 46 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 16 16 46
        35 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3098 ordered_query1118
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2047_1003 :
    rowColumnCheck integerGrams directData pair2047 1003 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1003
      46 46 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query2047.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1003
        2047 1003 0 0 46 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 17 17 46
        43 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3099 ordered_query1185
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2047_1053 :
    rowColumnCheck integerGrams directData pair2047 1053 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1053
      46 46 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query2047.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1053
        2047 1053 0 0 46 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 18 18 46
        171 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3100 ordered_query1252
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2047_1102 :
    rowColumnCheck integerGrams directData pair2047 1102 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1102
      46 46 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query2047.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1102
        2047 1102 0 0 46 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 19 19 46
        163 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3101 ordered_query1319
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2047_1150 :
    rowColumnCheck integerGrams directData pair2047 1150 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1150
      46 46 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query2047.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1150
        2047 1150 0 0 46 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 20 20 46
        39 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3102 ordered_query1386
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2047_1197 :
    rowColumnCheck integerGrams directData pair2047 1197 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1197
      46 46 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query2047.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1197
        2047 1197 0 0 46 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 21 21 46
        103 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3103 ordered_query1453
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2047_1243 :
    rowColumnCheck integerGrams directData pair2047 1243 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1243
      46 46 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query2047.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1243
        2047 1243 0 0 46 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 22 22 46
        99 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3104 ordered_query1520
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2047_1288 :
    rowColumnCheck integerGrams directData pair2047 1288 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1288
      46 46 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2047.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1288
        2047 1288 0 0 46 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 23 46
        3 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2047_1332 :
    rowColumnCheck integerGrams directData pair2047 1332 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1332
      46 46 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query2047.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1332
        2047 1332 0 0 46 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 24 24 46
        11 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3106 ordered_query1654
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2047_1375 :
    rowColumnCheck integerGrams directData pair2047 1375 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1375
      46 46 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query2047.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1375
        2047 1375 0 0 46 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 25 25 46
        139 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3107 ordered_query1721
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2047_1417 :
    rowColumnCheck integerGrams directData pair2047 1417 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1417
      46 46 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query2047.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1417
        2047 1417 0 0 46 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 26 26 46
        131 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3108 ordered_query1788
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2047_1458 :
    rowColumnCheck integerGrams directData pair2047 1458 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1458
      46 46 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query2047.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1458
        2047 1458 0 0 46 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 27 27 46
        7 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3109 ordered_query1855
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2047_1498 :
    rowColumnCheck integerGrams directData pair2047 1498 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1498
      46 46 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query2047.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1498
        2047 1498 0 0 46 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 28 28 46
        71 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3110 ordered_query1922
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2047_1537 :
    rowColumnCheck integerGrams directData pair2047 1537 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1537
      46 46 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query2047.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1537
        2047 1537 0 0 46 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 29 29 46
        67 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3111 ordered_query1989
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2047_1575 :
    rowColumnCheck integerGrams directData pair2047 1575 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1575
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1575
      46 46 30 30 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2047.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1575
        2047 1575 0 0 46 30 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 30 46
        1 1 19 9 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3112 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0769 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2047_1612 :
    rowColumnCheck integerGrams directData pair2047 1612 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1612
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1612
      46 46 31 31 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2047.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1612
        2047 1612 0 0 46 31 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 31 31 46
        9 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3113 ordered_query2123
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2047_1648 :
    rowColumnCheck integerGrams directData pair2047 1648 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1648
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1648
      46 46 32 32 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2047.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1648
        2047 1648 0 0 46 32 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 32 32 46
        137 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3114 ordered_query2190
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2047_1683 :
    rowColumnCheck integerGrams directData pair2047 1683 = true := by
  apply row_decoded_column integerGrams directData pair2047 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2047 pair1683
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2047 pair1683
      46 46 33 33 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2047.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2047 pair1683
        2047 1683 0 0 46 33 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2047 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 33 33 46
        129 2 16 7 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3115 ordered_query2257
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0455 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
