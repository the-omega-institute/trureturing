/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First044/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First044/ColumnBatches/Batch000.coefficient_2002_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Entries044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2002_0000 :
    rowColumnCheck integerGrams directData pair2002 0 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0000
      44 44 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2002.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0000
        2002 0 0 0 44 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2948 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 0 0 44
        3 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query2948 ordered_query0044
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2002_0067 :
    rowColumnCheck integerGrams directData pair2002 67 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0067
      44 44 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2002.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0067
        2002 67 0 0 44 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2949 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 1 1 44
        11 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2949 ordered_query0111
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2002_0133 :
    rowColumnCheck integerGrams directData pair2002 133 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0133
      44 44 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2002.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0133
        2002 133 0 0 44 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2950 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 2 2 44
        139 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2950 ordered_query0178
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2002_0198 :
    rowColumnCheck integerGrams directData pair2002 198 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0198
      44 44 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2002.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0198
        2002 198 0 0 44 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2951 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 3 3 44
        131 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2951 ordered_query0245
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2002_0262 :
    rowColumnCheck integerGrams directData pair2002 262 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0262
      44 44 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2002.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0262
        2002 262 0 0 44 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2952 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 4 4 44
        7 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2952 ordered_query0312
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2002_0325 :
    rowColumnCheck integerGrams directData pair2002 325 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0325
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0325
      44 44 5 5 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2002.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0325
        2002 325 0 0 44 5 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2953 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 5 5 44
        15 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2953 ordered_query0379
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2002_0387 :
    rowColumnCheck integerGrams directData pair2002 387 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0387
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0387
      44 44 6 6 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2002.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0387
        2002 387 0 0 44 6 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2954 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 6 6 44
        143 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2954 ordered_query0446
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2002_0448 :
    rowColumnCheck integerGrams directData pair2002 448 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0448
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0448
      44 44 7 7 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2002.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0448
        2002 448 0 0 44 7 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2955 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 7 7 44
        135 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2955 ordered_query0513
        mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2002_0508 :
    rowColumnCheck integerGrams directData pair2002 508 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0508
      44 44 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2002.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0508
        2002 508 0 0 44 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2956 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 8 8 44
        71 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2956 ordered_query0580
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2002_0567 :
    rowColumnCheck integerGrams directData pair2002 567 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0567
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0567
      44 44 9 9 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2002.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0567
        2002 567 0 0 44 9 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2957 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 9 9 44
        79 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2957 ordered_query0647
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2002_0625 :
    rowColumnCheck integerGrams directData pair2002 625 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0625
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0625
      44 44 10 10 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2002.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0625
        2002 625 0 0 44 10 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2958 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 10 10 44
        207 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2958 ordered_query0714
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2002_0682 :
    rowColumnCheck integerGrams directData pair2002 682 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0682
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0682
      44 44 11 11 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2002.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0682
        2002 682 0 0 44 11 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2959 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 11 11 44
        199 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2959 ordered_query0781
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2002_0738 :
    rowColumnCheck integerGrams directData pair2002 738 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0738
      44 44 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2002.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0738
        2002 738 0 0 44 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2960 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 12 12 44
        67 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query2960 ordered_query0848
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2002_0793 :
    rowColumnCheck integerGrams directData pair2002 793 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0793
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0793
      44 44 13 13 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2002.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0793
        2002 793 0 0 44 13 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2961 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 13 13 44
        75 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2961 ordered_query0915
        mixed_map075 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2002_0847 :
    rowColumnCheck integerGrams directData pair2002 847 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0847
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0847
      44 44 14 14 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2002.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0847
        2002 847 0 0 44 14 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2962 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 14 14 44
        203 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2962 ordered_query0982
        mixed_map203 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2002_0900 :
    rowColumnCheck integerGrams directData pair2002 900 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0900
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0900
      44 44 15 15 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2002.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0900
        2002 900 0 0 44 15 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2963 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 15 15 44
        195 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query2963 ordered_query1049
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2002_0952 :
    rowColumnCheck integerGrams directData pair2002 952 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair0952
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair0952
      44 44 16 16 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2002.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair0952
        2002 952 0 0 44 16 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2964 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 16 44
        1 1 17 7 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query2964 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0687 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2002_1003 :
    rowColumnCheck integerGrams directData pair2002 1003 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1003
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1003
      44 44 17 17 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2002.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1003
        2002 1003 0 0 44 17 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2965 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 17 17 44
        9 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2965 ordered_query1183
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2002_1053 :
    rowColumnCheck integerGrams directData pair2002 1053 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1053
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1053
      44 44 18 18 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2002.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1053
        2002 1053 0 0 44 18 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2966 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 18 18 44
        137 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2966 ordered_query1250
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2002_1102 :
    rowColumnCheck integerGrams directData pair2002 1102 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1102
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1102
      44 44 19 19 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2002.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1102
        2002 1102 0 0 44 19 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2967 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 19 19 44
        129 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2967 ordered_query1317
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2002_1150 :
    rowColumnCheck integerGrams directData pair2002 1150 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1150
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1150
      44 44 20 20 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2002.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1150
        2002 1150 0 0 44 20 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2968 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 20 20 44
        5 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2968 ordered_query1384
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2002_1197 :
    rowColumnCheck integerGrams directData pair2002 1197 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1197
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1197
      44 44 21 21 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2002.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1197
        2002 1197 0 0 44 21 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2969 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 21 21 44
        69 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2969 ordered_query1451
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2002_1243 :
    rowColumnCheck integerGrams directData pair2002 1243 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1243
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1243
      44 44 22 22 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2002.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1243
        2002 1243 0 0 44 22 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2970 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 22 22 44
        65 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query2970 ordered_query1518
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2002_1288 :
    rowColumnCheck integerGrams directData pair2002 1288 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1288
      44 44 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2002.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1288
        2002 1288 0 0 44 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2971 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 23 23 44
        33 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2971 ordered_query1585
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2002_1332 :
    rowColumnCheck integerGrams directData pair2002 1332 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1332
      44 44 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query2002.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1332
        2002 1332 0 0 44 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2972 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 24 24 44
        41 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2972 ordered_query1652
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2002_1375 :
    rowColumnCheck integerGrams directData pair2002 1375 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1375
      44 44 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query2002.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1375
        2002 1375 0 0 44 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2973 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 25 25 44
        169 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2973 ordered_query1719
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2002_1417 :
    rowColumnCheck integerGrams directData pair2002 1417 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1417
      44 44 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query2002.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1417
        2002 1417 0 0 44 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2974 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 26 26 44
        161 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2974 ordered_query1786
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2002_1458 :
    rowColumnCheck integerGrams directData pair2002 1458 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1458
      44 44 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query2002.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1458
        2002 1458 0 0 44 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2975 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 27 27 44
        37 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2975 ordered_query1853
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2002_1498 :
    rowColumnCheck integerGrams directData pair2002 1498 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1498
      44 44 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query2002.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1498
        2002 1498 0 0 44 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2976 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 28 28 44
        101 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2976 ordered_query1920
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2002_1537 :
    rowColumnCheck integerGrams directData pair2002 1537 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1537
      44 44 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query2002.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1537
        2002 1537 0 0 44 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2977 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 29 29 44
        97 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2977 ordered_query1987
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2002_1575 :
    rowColumnCheck integerGrams directData pair2002 1575 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1575
      44 44 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2002.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1575
        2002 1575 0 0 44 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2978 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 30 30 44
        35 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2978 ordered_query2054
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2002_1612 :
    rowColumnCheck integerGrams directData pair2002 1612 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1612
      44 44 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query2002.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1612
        2002 1612 0 0 44 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2979 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 31 31 44
        43 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2979 ordered_query2121
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2002_1648 :
    rowColumnCheck integerGrams directData pair2002 1648 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1648
      44 44 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query2002.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1648
        2002 1648 0 0 44 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2980 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 32 32 44
        171 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2980 ordered_query2188
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2002_1683 :
    rowColumnCheck integerGrams directData pair2002 1683 = true := by
  apply row_decoded_column integerGrams directData pair2002 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2002 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2002 pair1683
      44 44 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query2002.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2002 pair1683
        2002 1683 0 0 44 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2002 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2981 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 33 33 44
        163 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query2981 ordered_query2255
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
