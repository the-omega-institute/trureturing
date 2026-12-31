/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First045/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First045/ColumnBatches/Batch000.coefficient_2025_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Entries045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2025_0000 :
    rowColumnCheck integerGrams directData pair2025 0 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0000
      45 45 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2025.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0000
        2025 0 0 0 45 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 0 0 45
        35 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3015 ordered_query0045
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2025_0067 :
    rowColumnCheck integerGrams directData pair2025 67 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0067
      45 45 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2025.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0067
        2025 67 0 0 45 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 1 1 45
        43 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3016 ordered_query0112
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2025_0133 :
    rowColumnCheck integerGrams directData pair2025 133 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0133
      45 45 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2025.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0133
        2025 133 0 0 45 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 2 2 45
        171 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3017 ordered_query0179
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2025_0198 :
    rowColumnCheck integerGrams directData pair2025 198 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0198
      45 45 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2025.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0198
        2025 198 0 0 45 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 3 3 45
        163 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3018 ordered_query0246
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2025_0262 :
    rowColumnCheck integerGrams directData pair2025 262 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0262
      45 45 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2025.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0262
        2025 262 0 0 45 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 4 4 45
        39 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3019 ordered_query0313
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2025_0325 :
    rowColumnCheck integerGrams directData pair2025 325 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0325
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0325
      45 45 5 5 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0325
        2025 325 0 0 45 5 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 5 5 45
        47 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3020 ordered_query0380
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0387 :
    rowColumnCheck integerGrams directData pair2025 387 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0387
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0387
      45 45 6 6 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0387
        2025 387 0 0 45 6 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 6 6 45
        175 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3021 ordered_query0447
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0448 :
    rowColumnCheck integerGrams directData pair2025 448 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0448
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0448
      45 45 7 7 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0448
        2025 448 0 0 45 7 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 7 7 45
        167 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3022 ordered_query0514
        mixed_map167 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0508 :
    rowColumnCheck integerGrams directData pair2025 508 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0508
      45 45 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2025.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0508
        2025 508 0 0 45 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 8 8 45
        103 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3023 ordered_query0581
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2025_0567 :
    rowColumnCheck integerGrams directData pair2025 567 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0567
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0567
      45 45 9 9 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0567
        2025 567 0 0 45 9 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 9 9 45
        111 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3024 ordered_query0648
        mixed_map111 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0625 :
    rowColumnCheck integerGrams directData pair2025 625 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0625
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0625
      45 45 10 10 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0625
        2025 625 0 0 45 10 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 10 10 45
        239 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3025 ordered_query0715
        mixed_map239 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0682 :
    rowColumnCheck integerGrams directData pair2025 682 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0682
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0682
      45 45 11 11 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0682
        2025 682 0 0 45 11 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 11 11 45
        231 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3026 ordered_query0782
        mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0738 :
    rowColumnCheck integerGrams directData pair2025 738 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0738
      45 45 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2025.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0738
        2025 738 0 0 45 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 12 12 45
        99 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3027 ordered_query0849
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2025_0793 :
    rowColumnCheck integerGrams directData pair2025 793 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0793
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0793
      45 45 13 13 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0793
        2025 793 0 0 45 13 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 13 13 45
        107 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3028 ordered_query0916
        mixed_map107 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0847 :
    rowColumnCheck integerGrams directData pair2025 847 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0847
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0847
      45 45 14 14 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0847
        2025 847 0 0 45 14 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 14 14 45
        235 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3029 ordered_query0983
        mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0900 :
    rowColumnCheck integerGrams directData pair2025 900 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0900
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0900
      45 45 15 15 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2025.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0900
        2025 900 0 0 45 15 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 15 15 45
        227 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3030 ordered_query1050
        mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2025_0952 :
    rowColumnCheck integerGrams directData pair2025 952 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair0952
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair0952
      45 45 16 16 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2025.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair0952
        2025 952 0 0 45 16 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 16 16 45
        33 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3031 ordered_query1117
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2025_1003 :
    rowColumnCheck integerGrams directData pair2025 1003 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1003
      45 45 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1003
        2025 1003 0 0 45 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 17 17 45
        41 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3032 ordered_query1184
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1053 :
    rowColumnCheck integerGrams directData pair2025 1053 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1053
      45 45 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1053
        2025 1053 0 0 45 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 18 18 45
        169 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3033 ordered_query1251
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1102 :
    rowColumnCheck integerGrams directData pair2025 1102 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1102
      45 45 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1102
        2025 1102 0 0 45 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 19 19 45
        161 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3034 ordered_query1318
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1150 :
    rowColumnCheck integerGrams directData pair2025 1150 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1150
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1150
      45 45 20 20 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1150
        2025 1150 0 0 45 20 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 20 20 45
        37 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3035 ordered_query1385
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1197 :
    rowColumnCheck integerGrams directData pair2025 1197 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1197
      45 45 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1197
        2025 1197 0 0 45 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 21 21 45
        101 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3036 ordered_query1452
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1243 :
    rowColumnCheck integerGrams directData pair2025 1243 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1243
      45 45 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1243
        2025 1243 0 0 45 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 22 22 45
        97 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3037 ordered_query1519
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1288 :
    rowColumnCheck integerGrams directData pair2025 1288 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1288
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1288
      45 45 23 23 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2025.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1288
        2025 1288 0 0 45 23 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 23 45
        1 1 18 8 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3038 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0728 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2025_1332 :
    rowColumnCheck integerGrams directData pair2025 1332 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1332
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1332
      45 45 24 24 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1332
        2025 1332 0 0 45 24 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 24 45
        9 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3039 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1375 :
    rowColumnCheck integerGrams directData pair2025 1375 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1375
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1375
      45 45 25 25 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1375
        2025 1375 0 0 45 25 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 25 45
        137 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3040 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1417 :
    rowColumnCheck integerGrams directData pair2025 1417 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1417
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1417
      45 45 26 26 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1417
        2025 1417 0 0 45 26 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 26 45
        129 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3041 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1458 :
    rowColumnCheck integerGrams directData pair2025 1458 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1458
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1458
      45 45 27 27 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1458
        2025 1458 0 0 45 27 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 27 45
        5 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3042 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1498 :
    rowColumnCheck integerGrams directData pair2025 1498 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1498
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1498
      45 45 28 28 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1498
        2025 1498 0 0 45 28 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 28 45
        69 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3043 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1537 :
    rowColumnCheck integerGrams directData pair2025 1537 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1537
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1537
      45 45 29 29 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2025.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1537
        2025 1537 0 0 45 29 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 29 45
        65 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3044 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2025_1575 :
    rowColumnCheck integerGrams directData pair2025 1575 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1575
      45 45 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2025.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1575
        2025 1575 0 0 45 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 30 45
        3 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2025_1612 :
    rowColumnCheck integerGrams directData pair2025 1612 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1612
      45 45 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1612
        2025 1612 0 0 45 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 31 31 45
        11 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3046 ordered_query2122
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1648 :
    rowColumnCheck integerGrams directData pair2025 1648 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1648
      45 45 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1648
        2025 1648 0 0 45 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 32 32 45
        139 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3047 ordered_query2189
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2025_1683 :
    rowColumnCheck integerGrams directData pair2025 1683 = true := by
  apply row_decoded_column integerGrams directData pair2025 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2025 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2025 pair1683
      45 45 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query2025.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2025 pair1683
        2025 1683 0 0 45 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2025 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 33 33 45
        131 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3048 ordered_query2256
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
