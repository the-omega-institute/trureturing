/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First054/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First054/ColumnBatches/Batch000.coefficient_2187_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2187_0000 :
    rowColumnCheck integerGrams directData pair2187 0 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0000
      54 54 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2187.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0000
        2187 0 0 0 54 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 0 54
        19 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3618 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2187_0067 :
    rowColumnCheck integerGrams directData pair2187 67 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0067
      54 54 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2187.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0067
        2187 67 0 0 54 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 1 1 54
        27 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3619 ordered_query0121
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2187_0133 :
    rowColumnCheck integerGrams directData pair2187 133 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0133
      54 54 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2187.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0133
        2187 133 0 0 54 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 2 2 54
        155 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3620 ordered_query0188
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2187_0198 :
    rowColumnCheck integerGrams directData pair2187 198 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0198
      54 54 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2187.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0198
        2187 198 0 0 54 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 3 3 54
        147 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3621 ordered_query0255
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2187_0262 :
    rowColumnCheck integerGrams directData pair2187 262 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0262
      54 54 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2187.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0262
        2187 262 0 0 54 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 4 4 54
        23 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3622 ordered_query0322
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2187_0325 :
    rowColumnCheck integerGrams directData pair2187 325 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0325
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0325
      54 54 5 5 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2187.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0325
        2187 325 0 0 54 5 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 5 5 54
        31 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3623 ordered_query0389
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2187_0387 :
    rowColumnCheck integerGrams directData pair2187 387 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0387
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0387
      54 54 6 6 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2187.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0387
        2187 387 0 0 54 6 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 6 6 54
        159 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3624 ordered_query0456
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2187_0448 :
    rowColumnCheck integerGrams directData pair2187 448 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0448
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0448
      54 54 7 7 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2187.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0448
        2187 448 0 0 54 7 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 7 7 54
        151 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3625 ordered_query0523
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2187_0508 :
    rowColumnCheck integerGrams directData pair2187 508 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0508
      54 54 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2187.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0508
        2187 508 0 0 54 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 8 8 54
        87 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3626 ordered_query0590
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2187_0567 :
    rowColumnCheck integerGrams directData pair2187 567 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0567
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0567
      54 54 9 9 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2187.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0567
        2187 567 0 0 54 9 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3627 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 9 9 54
        95 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3627 ordered_query0657
        mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2187_0625 :
    rowColumnCheck integerGrams directData pair2187 625 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0625
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0625
      54 54 10 10 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2187.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0625
        2187 625 0 0 54 10 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3628 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 10 10 54
        223 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3628 ordered_query0724
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2187_0682 :
    rowColumnCheck integerGrams directData pair2187 682 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0682
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0682
      54 54 11 11 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2187.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0682
        2187 682 0 0 54 11 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3629 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 11 11 54
        215 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3629 ordered_query0791
        mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2187_0738 :
    rowColumnCheck integerGrams directData pair2187 738 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0738
      54 54 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2187.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0738
        2187 738 0 0 54 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 12 12 54
        83 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3630 ordered_query0858
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2187_0793 :
    rowColumnCheck integerGrams directData pair2187 793 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0793
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0793
      54 54 13 13 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2187.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0793
        2187 793 0 0 54 13 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3631 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 13 13 54
        91 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3631 ordered_query0925
        mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2187_0847 :
    rowColumnCheck integerGrams directData pair2187 847 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0847
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0847
      54 54 14 14 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2187.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0847
        2187 847 0 0 54 14 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 14 14 54
        219 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3632 ordered_query0992
        mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2187_0900 :
    rowColumnCheck integerGrams directData pair2187 900 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0900
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0900
      54 54 15 15 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2187.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0900
        2187 900 0 0 54 15 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3633 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 15 15 54
        211 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query3633 ordered_query1059
        mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2187_0952 :
    rowColumnCheck integerGrams directData pair2187 952 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair0952
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair0952
      54 54 16 16 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2187.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair0952
        2187 952 0 0 54 16 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 16 54
        17 1 17 7 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3634 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0687 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2187_1003 :
    rowColumnCheck integerGrams directData pair2187 1003 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1003
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1003
      54 54 17 17 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2187.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1003
        2187 1003 0 0 54 17 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 17 54
        25 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3635 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2187_1053 :
    rowColumnCheck integerGrams directData pair2187 1053 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1053
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1053
      54 54 18 18 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2187.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1053
        2187 1053 0 0 54 18 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 18 54
        153 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3636 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2187_1102 :
    rowColumnCheck integerGrams directData pair2187 1102 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1102
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1102
      54 54 19 19 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2187.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1102
        2187 1102 0 0 54 19 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 19 54
        145 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3637 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2187_1150 :
    rowColumnCheck integerGrams directData pair2187 1150 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1150
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1150
      54 54 20 20 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2187.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1150
        2187 1150 0 0 54 20 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 20 54
        21 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3638 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2187_1197 :
    rowColumnCheck integerGrams directData pair2187 1197 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1197
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1197
      54 54 21 21 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2187.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1197
        2187 1197 0 0 54 21 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 21 54
        85 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3639 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2187_1243 :
    rowColumnCheck integerGrams directData pair2187 1243 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1243
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1243
      54 54 22 22 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2187.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1243
        2187 1243 0 0 54 22 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 22 54
        81 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3640 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2187_1288 :
    rowColumnCheck integerGrams directData pair2187 1288 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1288
      54 54 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2187.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1288
        2187 1288 0 0 54 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 23 54
        49 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2187_1332 :
    rowColumnCheck integerGrams directData pair2187 1332 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1332
      54 54 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1332
        2187 1332 0 0 54 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 24 24 54
        57 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3642 ordered_query1662
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1375 :
    rowColumnCheck integerGrams directData pair2187 1375 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1375
      54 54 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1375
        2187 1375 0 0 54 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3643 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 25 25 54
        185 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3643 ordered_query1729
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1417 :
    rowColumnCheck integerGrams directData pair2187 1417 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1417
      54 54 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1417
        2187 1417 0 0 54 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3644 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 26 26 54
        177 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3644 ordered_query1796
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1458 :
    rowColumnCheck integerGrams directData pair2187 1458 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1458
      54 54 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1458
        2187 1458 0 0 54 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 27 27 54
        53 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3645 ordered_query1863
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1498 :
    rowColumnCheck integerGrams directData pair2187 1498 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1498
      54 54 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1498
        2187 1498 0 0 54 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3646 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 28 28 54
        117 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3646 ordered_query1930
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1537 :
    rowColumnCheck integerGrams directData pair2187 1537 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1537
      54 54 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1537
        2187 1537 0 0 54 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3647 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 29 29 54
        113 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3647 ordered_query1997
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1575 :
    rowColumnCheck integerGrams directData pair2187 1575 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1575
      54 54 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2187.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1575
        2187 1575 0 0 54 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3648 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 30 54
        51 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2187_1612 :
    rowColumnCheck integerGrams directData pair2187 1612 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1612
      54 54 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1612
        2187 1612 0 0 54 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3649 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 31 31 54
        59 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3649 ordered_query2131
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1648 :
    rowColumnCheck integerGrams directData pair2187 1648 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1648
      54 54 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1648
        2187 1648 0 0 54 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3650 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 32 54
        187 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3650 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1683 :
    rowColumnCheck integerGrams directData pair2187 1683 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1683
      54 54 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1683
        2187 1683 0 0 54 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 33 54
        179 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3651 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
