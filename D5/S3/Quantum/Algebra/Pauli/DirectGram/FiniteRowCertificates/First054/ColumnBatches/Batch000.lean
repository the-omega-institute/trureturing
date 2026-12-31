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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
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

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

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

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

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

theorem coefficient_2187_1717 :
    rowColumnCheck integerGrams directData pair2187 1717 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1717
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1717
      54 54 34 34 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1717
        2187 1717 0 0 54 34 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 34 34 54
        55 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3652 ordered_query2332
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1750 :
    rowColumnCheck integerGrams directData pair2187 1750 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1750
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1750
      54 54 35 35 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1750
        2187 1750 0 0 54 35 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 35 35 54
        119 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3653 ordered_query2399
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2187_1782 :
    rowColumnCheck integerGrams directData pair2187 1782 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1782
      54 54 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1782
        2187 1782 0 0 54 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 36 36 54
        115 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3654 ordered_query2466
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1813 :
    rowColumnCheck integerGrams directData pair2187 1813 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1813
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1813
      54 54 37 37 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2187.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1813
        2187 1813 0 0 54 37 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3655 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 37 54
        18 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2187_1843 :
    rowColumnCheck integerGrams directData pair2187 1843 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1843
      54 54 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1843
        2187 1843 0 0 54 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3656 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 38 54
        26 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3656 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1872 :
    rowColumnCheck integerGrams directData pair2187 1872 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1872
      54 54 39 39 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1872
        2187 1872 0 0 54 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3657 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 39 54
        154 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3657 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1900 :
    rowColumnCheck integerGrams directData pair2187 1900 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1900
      54 54 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1900
        2187 1900 0 0 54 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 40 54
        146 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3658 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1927 :
    rowColumnCheck integerGrams directData pair2187 1927 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1927
      54 54 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1927
        2187 1927 0 0 54 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 41 54
        22 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3659 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1953 :
    rowColumnCheck integerGrams directData pair2187 1953 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1953
      54 54 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1953
        2187 1953 0 0 54 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 42 42 54
        86 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3660 ordered_query2868
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_1978 :
    rowColumnCheck integerGrams directData pair2187 1978 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair1978
      54 54 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair1978
        2187 1978 0 0 54 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3661 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 43 54
        82 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3661 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_2002 :
    rowColumnCheck integerGrams directData pair2187 2002 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2002
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2002
      54 54 44 44 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2187.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2002
        2187 2002 0 0 54 44 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 44 54
        16 1 27 37 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3662 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1117 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2187_2025 :
    rowColumnCheck integerGrams directData pair2187 2025 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2025
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2025
      54 54 45 45 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2187.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2025
        2187 2025 0 0 54 45 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 45 54
        48 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3663 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2187_2047 :
    rowColumnCheck integerGrams directData pair2187 2047 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2047
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2047
      54 54 46 46 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2187.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2047
        2187 2047 0 0 54 46 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 46 54
        50 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2187_2068 :
    rowColumnCheck integerGrams directData pair2187 2068 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2068
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2068
      54 54 47 47 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2187.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2068
        2187 2068 0 0 54 47 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 47 54
        2 1 18 8 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3665 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0728 (by decide +kernel))
  · exact scalar065_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2187_2088 :
    rowColumnCheck integerGrams directData pair2187 2088 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2088
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2088
      54 54 48 48 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2187.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2088
        2187 2088 0 0 54 48 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 48 48 54
        10 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3666 ordered_query3270
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2187_2107 :
    rowColumnCheck integerGrams directData pair2187 2107 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2107
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2107
      54 54 49 49 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2187.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2107
        2187 2107 0 0 54 49 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 49 54
        138 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3667 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2187_2125 :
    rowColumnCheck integerGrams directData pair2187 2125 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2125
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2125
      54 54 50 50 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2187.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2125
        2187 2125 0 0 54 50 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 50 50 54
        130 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3668 ordered_query3404
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2187_2142 :
    rowColumnCheck integerGrams directData pair2187 2142 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2142
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2142
      54 54 51 51 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2187.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2142
        2187 2142 0 0 54 51 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 51 51 54
        6 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3669 ordered_query3471
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2187_2158 :
    rowColumnCheck integerGrams directData pair2187 2158 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2158
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2158
      54 54 52 52 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2187.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2158
        2187 2158 0 0 54 52 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3670 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 52 52 54
        70 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3670 ordered_query3538
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2187_2173 :
    rowColumnCheck integerGrams directData pair2187 2173 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2173
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2173
      54 54 53 53 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2187.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2173
        2187 2173 0 0 54 53 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 53 53 54
        66 2 15 6 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3671 ordered_query3605
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0426 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2187_2187 :
    rowColumnCheck integerGrams directData pair2187 2187 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2187
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2187
      54 54 54 54 128695636848020381690104523970
      38362529847845864109895476030
      pair_query2187.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2187
        2187 2187 0 0 54 54 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3672 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 54 54
        0 0 54 54 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3672 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_2187_2200 :
    rowColumnCheck integerGrams directData pair2187 2200 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2200
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2200
      54 54 55 55 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2187.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2200
        2187 2200 0 0 54 55 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 55 54
        32 1 38 28 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3673 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1548 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2187_2212 :
    rowColumnCheck integerGrams directData pair2187 2212 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2212
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2212
      54 54 56 56 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2187.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2212
        2187 2212 0 0 54 56 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 56 54
        34 1 28 38 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3674 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1158 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2187_2223 :
    rowColumnCheck integerGrams directData pair2187 2223 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2223
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2223
      54 54 57 57 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2187.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2223
        2187 2223 0 0 54 57 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 57 54
        3 2 21 24 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2187_2233 :
    rowColumnCheck integerGrams directData pair2187 2233 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2233
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2233
      54 54 58 58 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2233
        2187 2233 0 0 54 58 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 58 58 54
        11 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3676 ordered_query3940
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_2242 :
    rowColumnCheck integerGrams directData pair2187 2242 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2242
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2242
      54 54 59 59 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2242
        2187 2242 0 0 54 59 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 59 59 54
        139 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3677 ordered_query4007
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2187_2250 :
    rowColumnCheck integerGrams directData pair2187 2250 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2250
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2250
      54 54 60 60 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2250
        2187 2250 0 0 54 60 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 60 60 54
        131 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3678 ordered_query4074
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_2257 :
    rowColumnCheck integerGrams directData pair2187 2257 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2257
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2257
      54 54 61 61 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2257
        2187 2257 0 0 54 61 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 61 61 54
        7 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3679 ordered_query4141
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_2263 :
    rowColumnCheck integerGrams directData pair2187 2263 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2263
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2263
      54 54 62 62 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2263
        2187 2263 0 0 54 62 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 62 62 54
        71 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3680 ordered_query4208
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_2268 :
    rowColumnCheck integerGrams directData pair2187 2268 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2268
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2268
      54 54 63 63 234991000459037721666828060
      23630461384664711678333171940
      pair_query2187.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2268
        2187 2268 0 0 54 63 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 63 63 54
        67 3 15 16 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3681 ordered_query4275
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2187_2272 :
    rowColumnCheck integerGrams directData pair2187 2272 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2272
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2272
      54 54 64 64 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query2187.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2272
        2187 2272 0 0 54 64 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 64 54
        1 1 27 37 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query3682 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1117 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_2187_2275 :
    rowColumnCheck integerGrams directData pair2187 2275 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2275
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2275
      54 54 65 65 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2187.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2275
        2187 2275 0 0 54 65 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 65 54
        33 2 23 26 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3683 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2187_2277 :
    rowColumnCheck integerGrams directData pair2187 2277 = true := by
  apply row_decoded_column integerGrams directData pair2187 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2187 pair2277
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2187 pair2277
      54 54 66 66 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query2187.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2187 pair2277
        2187 2277 0 0 54 66 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query2187 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 66 54
        35 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query3684 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_2188_0030 :
    rowColumnCheck integerGrams directData pair2188 30 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair0030
    30 pair_query0030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair0030
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair0030
      54 55 0 30 0
      0 0 0 0
      pair_query2188.permutations pair_query0030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair0030
        2188 30 32 1 18 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query0030
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 30 55
        19 2 17 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3618 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 0 55
        51 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 30 54
        51 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3685 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 0 54
        19 2 18 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3715 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2188_0097 :
    rowColumnCheck integerGrams directData pair2188 97 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair0097
    97 pair_query0097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair0097
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair0097
      54 55 1 31 0
      0 0 0 0
      pair_query2188.permutations pair_query0097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair0097
        2188 97 32 1 18 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query0097
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 1 31 55
        27 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3619 ordered_query2132
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 31 1 55
        59 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3649 ordered_query0122
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 1 31 54
        59 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3686 ordered_query2131
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 31 1 54
        27 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3716 ordered_query0121
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2188_0163 :
    rowColumnCheck integerGrams directData pair2188 163 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair0163
    163 pair_query0163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair0163
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair0163
      54 55 2 32 0
      0 0 0 0
      pair_query2188.permutations pair_query0163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair0163
        2188 163 32 1 18 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query0163
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 2 32 55
        155 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3620 ordered_query2199
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 2 55
        187 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3650 ordered_query0189
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 2 32 54
        187 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3687 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 32 2 54
        155 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3717 ordered_query0188
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2188_0228 :
    rowColumnCheck integerGrams directData pair2188 228 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair0228
    228 pair_query0228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair0228
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair0228
      54 55 3 33 0
      0 0 0 0
      pair_query2188.permutations pair_query0228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair0228
        2188 228 32 1 18 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query0228
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 3 33 55
        147 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3621 ordered_query2266
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 3 55
        179 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3651 ordered_query0256
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 3 33 54
        179 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3688 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 33 3 54
        147 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3718 ordered_query0255
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2188_0292 :
    rowColumnCheck integerGrams directData pair2188 292 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair0292
    292 pair_query0292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair0292
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair0292
      54 55 4 34 0
      0 0 0 0
      pair_query2188.permutations pair_query0292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair0292
        2188 292 32 1 18 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query0292
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 4 34 55
        23 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3622 ordered_query2333
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 34 4 55
        55 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3652 ordered_query0323
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 4 34 54
        55 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3689 ordered_query2332
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 34 4 54
        23 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3719 ordered_query0322
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2188_0535 :
    rowColumnCheck integerGrams directData pair2188 535 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair0535
    535 pair_query0535.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair0535
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair0535
      54 55 8 35 0
      0 0 0 0
      pair_query2188.permutations pair_query0535.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair0535
        2188 535 32 1 18 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query0535
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 8 35 55
        87 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3626 ordered_query2400
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 35 8 55
        119 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3653 ordered_query0591
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 8 35 54
        119 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3693 ordered_query2399
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 35 8 54
        87 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3720 ordered_query0590
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2188_0762 :
    rowColumnCheck integerGrams directData pair2188 762 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair0762
    762 pair_query0762.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair0762
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair0762
      54 55 12 36 0
      0 0 0 0
      pair_query2188.permutations pair_query0762.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair0762
        2188 762 32 1 18 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query0762
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 12 36 55
        83 3 11 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3630 ordered_query2467
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 36 12 55
        115 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3654 ordered_query0859
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 12 36 54
        115 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3697 ordered_query2466
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 36 12 54
        83 3 12 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3721 ordered_query0858
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2188_0959 :
    rowColumnCheck integerGrams directData pair2188 959 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair0959
    959 pair_query0959.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair0959
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair0959
      54 55 16 23 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2188.permutations pair_query0959.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair0959
        2188 959 32 1 18 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query0959
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 23 55
        17 1 17 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3634 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 16 55
        49 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3641 ordered_query1127
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 16 23 54
        49 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3701 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 16 54
        17 1 18 7 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3708 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0727 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2188_1010 :
    rowColumnCheck integerGrams directData pair2188 1010 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair1010
    1010 pair_query1010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair1010
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair1010
      54 55 17 24 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2188.permutations pair_query1010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair1010
        2188 1010 32 1 18 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query1010
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 24 55
        25 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3635 ordered_query1663
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 24 17 55
        57 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3642 ordered_query1194
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 17 24 54
        57 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3702 ordered_query1662
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 24 17 54
        25 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3709 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2188_1060 :
    rowColumnCheck integerGrams directData pair2188 1060 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair1060
    1060 pair_query1060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair1060
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair1060
      54 55 18 25 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2188.permutations pair_query1060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair1060
        2188 1060 32 1 18 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query1060
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 25 55
        153 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3636 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 25 18 55
        185 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3643 ordered_query1261
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 18 25 54
        185 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3703 ordered_query1729
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 18 54
        153 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3710 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2188_1109 :
    rowColumnCheck integerGrams directData pair2188 1109 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair1109
    1109 pair_query1109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair1109
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair1109
      54 55 19 26 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2188.permutations pair_query1109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair1109
        2188 1109 32 1 18 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query1109
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 26 55
        145 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3637 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 26 19 55
        177 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3644 ordered_query1328
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 19 26 54
        177 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3704 ordered_query1796
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 19 54
        145 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3711 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2188_1157 :
    rowColumnCheck integerGrams directData pair2188 1157 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair1157
    1157 pair_query1157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair1157
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair1157
      54 55 20 27 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2188.permutations pair_query1157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair1157
        2188 1157 32 1 18 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query1157
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 27 55
        21 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3638 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 27 20 55
        53 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3645 ordered_query1395
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 20 27 54
        53 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3705 ordered_query1863
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 20 54
        21 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3712 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2188_1204 :
    rowColumnCheck integerGrams directData pair2188 1204 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair1204
    1204 pair_query1204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair1204
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair1204
      54 55 21 28 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2188.permutations pair_query1204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair1204
        2188 1204 32 1 18 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query1204
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 28 55
        85 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3639 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 28 21 55
        117 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3646 ordered_query1462
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 21 28 54
        117 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3706 ordered_query1930
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 21 54
        85 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3713 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2188_1250 :
    rowColumnCheck integerGrams directData pair2188 1250 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair1250
    1250 pair_query1250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair1250
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair1250
      54 55 22 29 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2188.permutations pair_query1250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair1250
        2188 1250 32 1 18 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query1250
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 29 55
        81 2 14 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3640 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 29 22 55
        113 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3647 ordered_query1529
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 22 29 54
        113 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3707 ordered_query1997
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 22 54
        81 2 15 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3714 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0425 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2188_1822 :
    rowColumnCheck integerGrams directData pair2188 1822 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair1822
    1822 pair_query1822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair1822
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair1822
      54 55 37 46 0
      0 0 0 0
      pair_query2188.permutations pair_query1822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair1822
        2188 1822 32 1 18 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query1822
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 46 55
        18 2 21 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 37 55
        50 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3664 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 46 54
        50 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3722 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 37 54
        18 2 22 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3731 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2188_2003 :
    rowColumnCheck integerGrams directData pair2188 2003 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair2003
    2003 pair_query2003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair2003
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair2003
      54 55 44 45 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2188.permutations pair_query2003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair2003
        2188 2003 32 1 18 17 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query2003
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 45 55
        16 1 27 38 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 44 55
        48 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3663 ordered_query3003
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 44 45 54
        48 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3729 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 44 54
        16 1 28 37 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1157 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2188_2077 :
    rowColumnCheck integerGrams directData pair2188 2077 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair2077
    2077 pair_query2077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair2077
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair2077
      54 55 47 56 0
      0 0 0 0
      pair_query2188.permutations pair_query2077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair2077
        2188 2077 32 1 18 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query2077
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 56 55
        2 1 18 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3665 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 47 55
        34 1 28 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 56 54
        34 1 18 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3732 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 47 54
        2 1 28 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1128 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2188_2188 :
    rowColumnCheck integerGrams directData pair2188 2188 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair2188
    2188 pair_query2188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair2188
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair2188
      54 55 54 55 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2188.permutations pair_query2188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair2188
        2188 2188 32 1 18 18 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query2188
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 55 55
        0 0 54 55 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3673 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 54 55
        32 1 38 38 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3673 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 55 54
        32 1 28 28 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 54 54
        0 0 55 54 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3740 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3739 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2188_2232 :
    rowColumnCheck integerGrams directData pair2188 2232 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair2232
    2232 pair_query2232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair2232
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair2232
      54 55 57 66 0
      0 0 0 0
      pair_query2188.permutations pair_query2232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair2232
        2188 2232 32 1 18 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query2232
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 66 55
        3 2 21 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 57 55
        35 2 22 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3684 ordered_query3874
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 57 66 54
        35 2 21 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3742 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 57 54
        3 2 22 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3751 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2188_2273 :
    rowColumnCheck integerGrams directData pair2188 2273 = true := by
  apply row_decoded_column integerGrams directData pair2188 pair2273
    2273 pair_query2273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2188 pair2273
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2188 pair2273
      54 55 64 65 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2188.permutations pair_query2273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2188 pair2273
        2188 2273 32 1 18 19 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2188 pair_query2273
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 65 55
        1 1 27 38 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 64 55
        33 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3683 ordered_query4343
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 64 65 54
        33 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3749 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 64 54
        1 1 28 37 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1157 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2189_0023 :
    rowColumnCheck integerGrams directData pair2189 23 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair0023
    23 pair_query0023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair0023
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair0023
      54 56 0 23 0
      0 0 0 0
      pair_query2189.permutations pair_query0023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair0023
        2189 23 34 1 18 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query0023
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 23 56
        19 2 17 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3618 ordered_query1597
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 0 56
        49 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query0056
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 0 23 54
        49 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3752 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 23 0 54
        19 2 19 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3775 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2189_0090 :
    rowColumnCheck integerGrams directData pair2189 90 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair0090
    90 pair_query0090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair0090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair0090
      54 56 1 24 0
      0 0 0 0
      pair_query2189.permutations pair_query0090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair0090
        2189 90 34 1 18 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query0090
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 1 24 56
        27 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3619 ordered_query1664
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 24 1 56
        57 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3642 ordered_query0123
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 1 24 54
        57 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3753 ordered_query1662
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 24 1 54
        27 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3776 ordered_query0121
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2189_0156 :
    rowColumnCheck integerGrams directData pair2189 156 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair0156
    156 pair_query0156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair0156
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair0156
      54 56 2 25 0
      0 0 0 0
      pair_query2189.permutations pair_query0156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair0156
        2189 156 34 1 18 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query0156
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 2 25 56
        155 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3620 ordered_query1731
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 25 2 56
        185 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3643 ordered_query0190
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 2 25 54
        185 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3754 ordered_query1729
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 25 2 54
        155 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3777 ordered_query0188
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2189_0221 :
    rowColumnCheck integerGrams directData pair2189 221 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair0221
    221 pair_query0221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair0221
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair0221
      54 56 3 26 0
      0 0 0 0
      pair_query2189.permutations pair_query0221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair0221
        2189 221 34 1 18 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query0221
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 3 26 56
        147 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3621 ordered_query1798
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 26 3 56
        177 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3644 ordered_query0257
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 3 26 54
        177 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3755 ordered_query1796
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 26 3 54
        147 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3778 ordered_query0255
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2189_0285 :
    rowColumnCheck integerGrams directData pair2189 285 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair0285
    285 pair_query0285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair0285
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair0285
      54 56 4 27 0
      0 0 0 0
      pair_query2189.permutations pair_query0285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair0285
        2189 285 34 1 18 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query0285
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 4 27 56
        23 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3622 ordered_query1865
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 27 4 56
        53 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3645 ordered_query0324
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 4 27 54
        53 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3756 ordered_query1863
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 27 4 54
        23 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3779 ordered_query0322
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2189_0528 :
    rowColumnCheck integerGrams directData pair2189 528 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair0528
    528 pair_query0528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair0528
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair0528
      54 56 8 28 0
      0 0 0 0
      pair_query2189.permutations pair_query0528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair0528
        2189 528 34 1 18 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query0528
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 8 28 56
        87 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3626 ordered_query1932
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 28 8 56
        117 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3646 ordered_query0592
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 8 28 54
        117 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3760 ordered_query1930
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 28 8 54
        87 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3780 ordered_query0590
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2189_0755 :
    rowColumnCheck integerGrams directData pair2189 755 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair0755
    755 pair_query0755.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair0755
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair0755
      54 56 12 29 0
      0 0 0 0
      pair_query2189.permutations pair_query0755.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair0755
        2189 755 34 1 18 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query0755
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 12 29 56
        83 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3630 ordered_query1999
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 29 12 56
        113 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3647 ordered_query0860
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 12 29 54
        113 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3764 ordered_query1997
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 29 12 54
        83 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3781 ordered_query0858
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2189_0966 :
    rowColumnCheck integerGrams directData pair2189 966 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair0966
    966 pair_query0966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair0966
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair0966
      54 56 16 30 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2189.permutations pair_query0966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair0966
        2189 966 34 1 18 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query0966
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 30 56
        17 1 17 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3634 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0689 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 16 56
        51 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3648 ordered_query1128
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 16 30 54
        51 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3768 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 16 54
        17 1 19 7 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3782 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0767 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2189_1017 :
    rowColumnCheck integerGrams directData pair2189 1017 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair1017
    1017 pair_query1017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair1017
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair1017
      54 56 17 31 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2189.permutations pair_query1017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair1017
        2189 1017 34 1 18 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query1017
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 31 56
        25 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3635 ordered_query2133
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 31 17 56
        59 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3649 ordered_query1195
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 17 31 54
        59 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3769 ordered_query2131
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 31 17 54
        25 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3783 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2189_1067 :
    rowColumnCheck integerGrams directData pair2189 1067 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair1067
    1067 pair_query1067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair1067
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair1067
      54 56 18 32 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2189.permutations pair_query1067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair1067
        2189 1067 34 1 18 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query1067
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 32 56
        153 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3636 ordered_query2200
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 18 56
        187 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3650 ordered_query1262
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 18 32 54
        187 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3770 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 32 18 54
        153 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3784 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2189_1116 :
    rowColumnCheck integerGrams directData pair2189 1116 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair1116
    1116 pair_query1116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair1116
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair1116
      54 56 19 33 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2189.permutations pair_query1116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair1116
        2189 1116 34 1 18 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query1116
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 33 56
        145 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3637 ordered_query2267
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 19 56
        179 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3651 ordered_query1329
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 19 33 54
        179 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3771 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 33 19 54
        145 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3785 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2189_1164 :
    rowColumnCheck integerGrams directData pair2189 1164 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair1164
    1164 pair_query1164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair1164
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair1164
      54 56 20 34 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2189.permutations pair_query1164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair1164
        2189 1164 34 1 18 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query1164
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 34 56
        21 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3638 ordered_query2334
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 34 20 56
        55 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3652 ordered_query1396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 20 34 54
        55 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3772 ordered_query2332
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 34 20 54
        21 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3786 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2189_1211 :
    rowColumnCheck integerGrams directData pair2189 1211 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair1211
    1211 pair_query1211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair1211
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair1211
      54 56 21 35 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2189.permutations pair_query1211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair1211
        2189 1211 34 1 18 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query1211
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 35 56
        85 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3639 ordered_query2401
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 35 21 56
        119 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3653 ordered_query1463
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 21 35 54
        119 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3773 ordered_query2399
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 35 21 54
        85 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3787 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2189_1257 :
    rowColumnCheck integerGrams directData pair2189 1257 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair1257
    1257 pair_query1257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair1257
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair1257
      54 56 22 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2189.permutations pair_query1257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair1257
        2189 1257 34 1 18 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query1257
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 36 56
        81 2 14 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3640 ordered_query2468
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 36 22 56
        115 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3654 ordered_query1530
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 22 36 54
        115 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3774 ordered_query2466
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 36 22 54
        81 2 16 5 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3788 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0453 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2189_1821 :
    rowColumnCheck integerGrams directData pair2189 1821 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair1821
    1821 pair_query1821.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair1821
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair1821
      54 56 37 45 0
      0 0 0 0
      pair_query2189.permutations pair_query1821.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair1821
        2189 1821 34 1 18 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query1821
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 45 56
        18 2 21 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query3071
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 37 56
        48 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query2535
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 37 45 54
        48 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3789 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 45 37 54
        18 2 23 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3797 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2189_2004 :
    rowColumnCheck integerGrams directData pair2189 2004 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair2004
    2004 pair_query2004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair2004
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair2004
      54 56 44 46 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2189.permutations pair_query2004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair2004
        2189 2004 34 1 18 17 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query2004
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 46 56
        16 1 27 39 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 44 56
        50 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query3004
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 44 46 54
        50 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3796 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 44 54
        16 1 29 37 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1197 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2189_2076 :
    rowColumnCheck integerGrams directData pair2189 2076 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair2076
    2076 pair_query2076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair2076
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair2076
      54 56 47 55 0
      0 0 0 0
      pair_query2189.permutations pair_query2076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair2076
        2189 2076 34 1 18 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query2076
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 55 56
        2 1 18 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3665 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 47 56
        32 1 38 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3673 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 55 54
        32 1 18 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3799 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 47 54
        2 1 38 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3807 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1528 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2189_2189 :
    rowColumnCheck integerGrams directData pair2189 2189 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair2189
    2189 pair_query2189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair2189
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair2189
      54 56 54 56 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2189.permutations pair_query2189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair2189
        2189 2189 34 1 18 18 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query2189
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 56 56
        0 0 54 56 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3674 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 54 56
        34 1 28 28 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 56 54
        34 1 38 38 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 54 54
        0 0 56 54 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3806 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2189_2231 :
    rowColumnCheck integerGrams directData pair2189 2231 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair2231
    2231 pair_query2231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair2231
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair2231
      54 56 57 65 0
      0 0 0 0
      pair_query2189.permutations pair_query2231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair2231
        2189 2231 34 1 18 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query2231
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 65 56
        3 2 21 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query4411
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 57 56
        33 2 23 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3683 ordered_query3875
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 57 65 54
        33 2 21 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3809 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 65 57 54
        3 2 23 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3817 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2189_2274 :
    rowColumnCheck integerGrams directData pair2189 2274 = true := by
  apply row_decoded_column integerGrams directData pair2189 pair2274
    2274 pair_query2274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2189 pair2274
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2189 pair2274
      54 56 64 66 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2189.permutations pair_query2274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2189 pair2274
        2189 2274 34 1 18 19 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2189 pair_query2274
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 66 56
        1 1 27 39 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 64 56
        35 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3684 ordered_query4344
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 64 66 54
        35 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3816 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 64 54
        1 1 29 37 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1197 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2190_0044 :
    rowColumnCheck integerGrams directData pair2190 44 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair0044
    44 pair_query0044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair0044
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair0044
      54 57 0 44 0
      0 0 0 0
      pair_query2190.permutations pair_query0044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair0044
        2190 44 3 2 11 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query0044
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 44 57
        19 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3618 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 0 57
        16 1 27 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 44 54
        16 1 10 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3819 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 0 54
        19 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2190_0973 :
    rowColumnCheck integerGrams directData pair2190 973 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair0973
    973 pair_query0973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair0973
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair0973
      54 57 16 37 0
      0 0 0 0
      pair_query2190.permutations pair_query0973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair0973
        2190 973 3 2 11 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query0973
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 37 57
        17 1 17 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0700 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 16 57
        18 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 37 54
        18 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 16 54
        17 1 30 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1207 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2190_1024 :
    rowColumnCheck integerGrams directData pair2190 1024 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair1024
    1024 pair_query1024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair1024
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair1024
      54 57 17 38 0
      0 0 0 0
      pair_query2190.permutations pair_query1024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair1024
        2190 1024 3 2 11 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query1024
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 38 57
        25 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3635 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 17 57
        26 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3656 ordered_query1196
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 17 38 54
        26 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3836 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 17 54
        25 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3857 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2190_1074 :
    rowColumnCheck integerGrams directData pair2190 1074 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair1074
    1074 pair_query1074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair1074
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair1074
      54 57 18 39 0
      0 0 0 0
      pair_query2190.permutations pair_query1074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair1074
        2190 1074 3 2 11 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query1074
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 39 57
        153 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3636 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 18 57
        154 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3657 ordered_query1263
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 18 39 54
        154 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3837 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 18 54
        153 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3858 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2190_1123 :
    rowColumnCheck integerGrams directData pair2190 1123 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair1123
    1123 pair_query1123.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair1123
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair1123
      54 57 19 40 0
      0 0 0 0
      pair_query2190.permutations pair_query1123.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair1123
        2190 1123 3 2 11 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query1123
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 40 57
        145 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 19 57
        146 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3658 ordered_query1330
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 19 40 54
        146 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3838 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 19 54
        145 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3859 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2190_1171 :
    rowColumnCheck integerGrams directData pair2190 1171 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair1171
    1171 pair_query1171.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair1171
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair1171
      54 57 20 41 0
      0 0 0 0
      pair_query2190.permutations pair_query1171.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair1171
        2190 1171 3 2 11 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query1171
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 41 57
        21 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3638 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 20 57
        22 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3659 ordered_query1397
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 20 41 54
        22 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3839 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 20 54
        21 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2190_1218 :
    rowColumnCheck integerGrams directData pair2190 1218 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair1218
    1218 pair_query1218.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair1218
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair1218
      54 57 21 42 0
      0 0 0 0
      pair_query2190.permutations pair_query1218.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair1218
        2190 1218 3 2 11 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query1218
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 42 57
        85 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3639 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 42 21 57
        86 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3660 ordered_query1464
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 21 42 54
        86 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3840 ordered_query2868
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 21 54
        85 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2190_1264 :
    rowColumnCheck integerGrams directData pair2190 1264 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair1264
    1264 pair_query1264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair1264
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair1264
      54 57 22 43 0
      0 0 0 0
      pair_query2190.permutations pair_query1264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair1264
        2190 1264 3 2 11 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query1264
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 43 57
        81 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3640 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 22 57
        82 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3661 ordered_query1531
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 22 43 54
        82 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3841 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 22 54
        81 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2190_1311 :
    rowColumnCheck integerGrams directData pair2190 1311 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair1311
    1311 pair_query1311.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair1311
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair1311
      54 57 23 46 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query2190.permutations pair_query1311.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair1311
        2190 1311 3 2 11 8 14
        1 1 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query1311
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 46 57
        49 2 19 21 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3641 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 23 57
        50 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 46 54
        50 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3842 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 23 54
        49 2 24 8 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query3865 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_2190_1590 :
    rowColumnCheck integerGrams directData pair2190 1590 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair1590
    1590 pair_query1590.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair1590
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair1590
      54 57 30 45 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query2190.permutations pair_query1590.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair1590
        2190 1590 3 2 11 9 14
        1 1 (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query1590
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 45 57
        51 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 30 57
        48 2 23 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 45 54
        48 2 10 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 30 54
        51 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query3864 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_2190_2085 :
    rowColumnCheck integerGrams directData pair2190 2085 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair2085
    2085 pair_query2085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair2085
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair2085
      54 57 47 64 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query2190.permutations pair_query2085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair2085
        2190 2085 3 2 11 10 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query2085
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 64 57
        2 1 18 19 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3665 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 47 57
        1 1 27 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 64 54
        1 1 30 37 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3866 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 47 54
        2 1 9 8 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0368 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_2190_2190 :
    rowColumnCheck integerGrams directData pair2190 2190 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair2190
    2190 pair_query2190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair2190
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair2190
      54 57 54 57 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query2190.permutations pair_query2190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair2190
        2190 2190 3 2 11 11 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query2190
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 57 57
        0 0 54 57 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3672 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 54 57
        3 2 21 21 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 57 54
        3 2 24 24 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 54 54
        0 0 57 54 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3873 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_2190_2211 :
    rowColumnCheck integerGrams directData pair2190 2211 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair2211
    2211 pair_query2211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair2211
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair2211
      54 57 55 66 0
      0 0 0 0
      pair_query2190.permutations pair_query2211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair2211
        2190 2211 3 2 11 12 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query2211
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 66 57
        32 1 38 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3673 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 55 57
        35 2 22 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3684 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 66 54
        35 2 24 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3874 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 55 54
        32 1 9 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0388 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2190_2221 :
    rowColumnCheck integerGrams directData pair2190 2221 = true := by
  apply row_decoded_column integerGrams directData pair2190 pair2221
    2221 pair_query2221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2190 pair2221
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2190 pair2221
      54 57 56 65 0
      0 0 0 0
      pair_query2190.permutations pair_query2221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2190 pair2221
        2190 2221 3 2 11 13 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2190 pair_query2221
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 65 57
        34 1 28 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 56 57
        33 2 23 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3683 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 65 54
        33 2 24 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 56 54
        34 1 9 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0398 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2191_0110 :
    rowColumnCheck integerGrams directData pair2191 110 = true := by
  apply row_decoded_column integerGrams directData pair2191 pair0110
    110 pair_query0110.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2191 pair0110
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2191 pair0110
      54 58 1 44 0
      0 0 0 0
      pair_query2191.permutations pair_query0110.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2191 pair0110
        2191 110 11 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2191 pair_query0110
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 1 44 58
        27 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3619 ordered_query3006
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 1 58
        16 1 27 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 44 54
        16 1 11 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3887 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 44 1 54
        27 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3930 ordered_query0121
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2191_0974 :
    rowColumnCheck integerGrams directData pair2191 974 = true := by
  apply row_decoded_column integerGrams directData pair2191 pair0974
    974 pair_query0974.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2191 pair0974
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2191 pair0974
      54 58 16 38 0
      0 0 0 0
      pair_query2191.permutations pair_query0974.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2191 pair0974
        2191 974 11 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2191 pair_query0974
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 38 58
        17 1 17 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 16 58
        26 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3656 ordered_query1130
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 16 38 54
        26 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3902 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 16 54
        17 1 31 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1247 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2191_1023 :
    rowColumnCheck integerGrams directData pair2191 1023 = true := by
  apply row_decoded_column integerGrams directData pair2191 pair1023
    1023 pair_query1023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2191 pair1023
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2191 pair1023
      54 58 17 37 0
      0 0 0 0
      pair_query2191.permutations pair_query1023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2191 pair1023
        2191 1023 11 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2191 pair_query1023
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 37 58
        25 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3635 ordered_query2537
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 17 58
        18 2 21 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 37 54
        18 2 11 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3903 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 37 17 54
        25 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3923 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2191_1075 :
    rowColumnCheck integerGrams directData pair2191 1075 = true := by
  apply row_decoded_column integerGrams directData pair2191 pair1075
    1075 pair_query1075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2191 pair1075
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2191 pair1075
      54 58 18 40 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2191.permutations pair_query1075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2191 pair1075
        2191 1075 11 3 8 3 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2191 pair_query1075
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 40 58
        153 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3636 ordered_query2738
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 18 58
        146 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3658 ordered_query1264
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 18 40 54
        146 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3904 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 40 18 54
        153 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3926 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2191_1122 :
    rowColumnCheck integerGrams directData pair2191 1122 = true := by
  apply row_decoded_column integerGrams directData pair2191 pair1122
    1122 pair_query1122.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2191 pair1122
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2191 pair1122
      54 58 19 39 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2191.permutations pair_query1122.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2191 pair1122
        2191 1122 11 3 8 4 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2191 pair_query1122
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 39 58
        145 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3637 ordered_query2671
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 19 58
        154 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3657 ordered_query1331
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 19 39 54
        154 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3905 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 39 19 54
        145 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3925 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2191_1354 :
    rowColumnCheck integerGrams directData pair2191 1354 = true := by
  apply row_decoded_column integerGrams directData pair2191 pair1354
    1354 pair_query1354.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2191 pair1354
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2191 pair1354
      54 58 24 46 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2191.permutations pair_query1354.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2191 pair1354
        2191 1354 11 3 8 5 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2191 pair_query1354
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 24 46 58
        57 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3642 ordered_query3140
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 24 58
        50 2 22 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query1666
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 24 46 54
        50 2 11 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3910 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 46 24 54
        57 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3932 ordered_query1662
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2191_1626 :
    rowColumnCheck integerGrams directData pair2191 1626 = true := by
  apply row_decoded_column integerGrams directData pair2191 pair1626
    1626 pair_query1626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2191 pair1626
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2191 pair1626
      54 58 31 45 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2191.permutations pair_query1626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2191 pair1626
        2191 1626 11 3 8 6 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2191 pair_query1626
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 31 45 58
        59 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3649 ordered_query3073
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 31 58
        48 2 23 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query2135
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0646 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 31 45 54
        48 2 11 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3917 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 45 31 54
        59 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3931 ordered_query2131
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2191_2104 :
    rowColumnCheck integerGrams directData pair2191 2104 = true := by
  apply row_decoded_column integerGrams directData pair2191 pair2104
    2104 pair_query2104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2191 pair2104
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2191 pair2104
      54 58 48 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2191.permutations pair_query2104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2191 pair2104
        2191 2104 11 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2191 pair_query2104
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 48 64 58
        10 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3666 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 48 58
        1 1 27 21 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 64 54
        1 1 31 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 48 54
        10 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3950 ordered_query3270
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2191_2191 :
    rowColumnCheck integerGrams directData pair2191 2191 = true := by
  apply row_decoded_column integerGrams directData pair2191 pair2191
    2191 pair_query2191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2191 pair2191
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2191 pair2191
      54 58 54 58 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2191.permutations pair_query2191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2191 pair2191
        2191 2191 11 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2191 pair_query2191
        holo_map011 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 58 58
        0 0 54 58 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 58 54 58
        11 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3676 ordered_query3676
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 54 58 54
        11 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3940 ordered_query3940
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 54 54
        0 0 58 54 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3940 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2192_0175 :
    rowColumnCheck integerGrams directData pair2192 175 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair0175
    175 pair_query0175.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair0175
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair0175
      54 59 2 44 0
      0 0 0 0
      pair_query2192.permutations pair_query0175.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair0175
        2192 175 139 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query0175
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 2 44 59
        155 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3620 ordered_query3007
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 2 59
        16 1 27 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 44 54
        16 1 12 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3955 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 44 2 54
        155 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3997 ordered_query0188
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2192_0975 :
    rowColumnCheck integerGrams directData pair2192 975 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair0975
    975 pair_query0975.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair0975
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair0975
      54 59 16 39 0
      0 0 0 0
      pair_query2192.permutations pair_query0975.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair0975
        2192 975 139 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query0975
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 39 59
        17 1 17 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 16 59
        154 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3657 ordered_query1131
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 16 39 54
        154 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3969 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 16 54
        17 1 32 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3992 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1287 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2192_1026 :
    rowColumnCheck integerGrams directData pair2192 1026 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair1026
    1026 pair_query1026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair1026
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair1026
      54 59 17 40 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2192.permutations pair_query1026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair1026
        2192 1026 139 3 8 3 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query1026
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 40 59
        25 2 14 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3635 ordered_query2739
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 17 59
        146 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3658 ordered_query1198
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 17 40 54
        146 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3970 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 40 17 54
        25 2 26 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3993 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2192_1072 :
    rowColumnCheck integerGrams directData pair2192 1072 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair1072
    1072 pair_query1072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair1072
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair1072
      54 59 18 37 0
      0 0 0 0
      pair_query2192.permutations pair_query1072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair1072
        2192 1072 139 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query1072
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 37 59
        153 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3636 ordered_query2538
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 18 59
        18 2 21 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 37 54
        18 2 12 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3971 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 37 18 54
        153 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3990 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2192_1121 :
    rowColumnCheck integerGrams directData pair2192 1121 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair1121
    1121 pair_query1121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair1121
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair1121
      54 59 19 38 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2192.permutations pair_query1121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair1121
        2192 1121 139 3 8 4 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query1121
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 38 59
        145 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 19 59
        26 3 15 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3656 ordered_query1332
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 19 38 54
        26 3 9 16 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3972 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 19 54
        145 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3991 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2192_1396 :
    rowColumnCheck integerGrams directData pair2192 1396 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair1396
    1396 pair_query1396.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair1396
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair1396
      54 59 25 46 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2192.permutations pair_query1396.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair1396
        2192 1396 139 3 8 5 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query1396
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 25 46 59
        185 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3643 ordered_query3141
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 25 59
        50 2 22 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 46 54
        50 2 12 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3978 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 46 25 54
        185 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3999 ordered_query1729
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2192_1661 :
    rowColumnCheck integerGrams directData pair2192 1661 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair1661
    1661 pair_query1661.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair1661
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair1661
      54 59 32 45 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2192.permutations pair_query1661.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair1661
        2192 1661 139 3 8 6 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query1661
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 45 59
        187 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3650 ordered_query3074
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 32 59
        48 2 23 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 45 54
        48 2 12 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3985 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 45 32 54
        187 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3998 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2192_2122 :
    rowColumnCheck integerGrams directData pair2192 2122 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair2122
    2122 pair_query2122.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair2122
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair2122
      54 59 49 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2192.permutations pair_query2122.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair2122
        2192 2122 139 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query2122
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 64 59
        138 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3667 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 49 59
        1 1 27 22 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 64 54
        1 1 32 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 49 54
        138 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4017 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2192_2192 :
    rowColumnCheck integerGrams directData pair2192 2192 = true := by
  apply row_decoded_column integerGrams directData pair2192 pair2192
    2192 pair_query2192.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2192 pair2192
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2192 pair2192
      54 59 54 59 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2192.permutations pair_query2192.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2192 pair2192
        2192 2192 139 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2192 pair_query2192
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 59 59
        0 0 54 59 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 59 54 59
        139 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3677 ordered_query3677
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 54 59 54
        139 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4007 ordered_query4007
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 54 54
        0 0 59 54 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4007 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2193_0239 :
    rowColumnCheck integerGrams directData pair2193 239 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair0239
    239 pair_query0239.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair0239
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair0239
      54 60 3 44 0
      0 0 0 0
      pair_query2193.permutations pair_query0239.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair0239
        2193 239 131 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query0239
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 3 44 60
        147 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3621 ordered_query3008
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 3 60
        16 1 27 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 44 54
        16 1 13 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4023 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 44 3 54
        147 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4064 ordered_query0255
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2193_0976 :
    rowColumnCheck integerGrams directData pair2193 976 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair0976
    976 pair_query0976.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair0976
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair0976
      54 60 16 40 0
      0 0 0 0
      pair_query2193.permutations pair_query0976.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair0976
        2193 976 131 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query0976
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 40 60
        17 1 17 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 16 60
        146 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3658 ordered_query1132
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 16 40 54
        146 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4036 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 16 54
        17 1 33 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1327 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2193_1025 :
    rowColumnCheck integerGrams directData pair2193 1025 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair1025
    1025 pair_query1025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair1025
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair1025
      54 60 17 39 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2193.permutations pair_query1025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair1025
        2193 1025 131 3 8 4 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query1025
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 17 39 60
        25 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3635 ordered_query2673
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 17 60
        154 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3657 ordered_query1199
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 17 39 54
        154 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4037 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 39 17 54
        25 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4059 ordered_query1193
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2193_1073 :
    rowColumnCheck integerGrams directData pair2193 1073 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair1073
    1073 pair_query1073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair1073
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair1073
      54 60 18 38 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2193.permutations pair_query1073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair1073
        2193 1073 131 3 8 3 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query1073
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 38 60
        153 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3636 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 18 60
        26 3 15 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3656 ordered_query1266
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 18 38 54
        26 3 10 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4038 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 18 54
        153 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4058 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2193_1120 :
    rowColumnCheck integerGrams directData pair2193 1120 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair1120
    1120 pair_query1120.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair1120
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair1120
      54 60 19 37 0
      0 0 0 0
      pair_query2193.permutations pair_query1120.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair1120
        2193 1120 131 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query1120
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 19 37 60
        145 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3637 ordered_query2539
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 19 60
        18 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 37 54
        18 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4039 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 37 19 54
        145 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4057 ordered_query1327
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2193_1437 :
    rowColumnCheck integerGrams directData pair2193 1437 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair1437
    1437 pair_query1437.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair1437
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair1437
      54 60 26 46 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2193.permutations pair_query1437.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair1437
        2193 1437 131 3 8 5 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query1437
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 26 46 60
        177 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3644 ordered_query3142
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 26 60
        50 2 22 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query1802
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 26 46 54
        50 2 13 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4046 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 46 26 54
        177 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4066 ordered_query1796
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2193_1695 :
    rowColumnCheck integerGrams directData pair2193 1695 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair1695
    1695 pair_query1695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair1695
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair1695
      54 60 33 45 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2193.permutations pair_query1695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair1695
        2193 1695 131 3 8 6 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query1695
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 45 60
        179 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3651 ordered_query3075
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 33 60
        48 2 23 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0648 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 45 54
        48 2 13 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4053 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 45 33 54
        179 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4065 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2193_2139 :
    rowColumnCheck integerGrams directData pair2193 2139 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair2139
    2139 pair_query2139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair2139
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair2139
      54 60 50 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2193.permutations pair_query2139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair2139
        2193 2139 131 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query2139
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 50 64 60
        130 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3668 ordered_query4348
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 50 60
        1 1 27 23 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 64 54
        1 1 33 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 64 50 54
        130 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4084 ordered_query3404
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2193_2193 :
    rowColumnCheck integerGrams directData pair2193 2193 = true := by
  apply row_decoded_column integerGrams directData pair2193 pair2193
    2193 pair_query2193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2193 pair2193
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2193 pair2193
      54 60 54 60 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2193.permutations pair_query2193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2193 pair2193
        2193 2193 131 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2193 pair_query2193
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 60 60
        0 0 54 60 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 60 54 60
        131 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3678 ordered_query3678
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 54 60 54
        131 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4074 ordered_query4074
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 54 54
        0 0 60 54 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4074 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2194_0302 :
    rowColumnCheck integerGrams directData pair2194 302 = true := by
  apply row_decoded_column integerGrams directData pair2194 pair0302
    302 pair_query0302.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2194 pair0302
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2194 pair0302
      54 61 4 44 0
      0 0 0 0
      pair_query2194.permutations pair_query0302.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2194 pair0302
        2194 302 7 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2194 pair_query0302
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 4 44 61
        23 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3622 ordered_query3009
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 4 61
        16 1 27 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 44 54
        16 1 14 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 44 4 54
        23 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4131 ordered_query0322
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2194_0977 :
    rowColumnCheck integerGrams directData pair2194 977 = true := by
  apply row_decoded_column integerGrams directData pair2194 pair0977
    977 pair_query0977.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2194 pair0977
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2194 pair0977
      54 61 16 41 0
      0 0 0 0
      pair_query2194.permutations pair_query0977.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2194 pair0977
        2194 977 7 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2194 pair_query0977
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 41 61
        17 1 17 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 16 61
        22 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3659 ordered_query1133
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 16 41 54
        22 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4103 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 16 54
        17 1 34 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1367 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2194_1167 :
    rowColumnCheck integerGrams directData pair2194 1167 = true := by
  apply row_decoded_column integerGrams directData pair2194 pair1167
    1167 pair_query1167.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2194 pair1167
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2194 pair1167
      54 61 20 37 0
      0 0 0 0
      pair_query2194.permutations pair_query1167.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2194 pair1167
        2194 1167 7 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2194 pair_query1167
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 37 61
        21 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3638 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 20 61
        18 2 21 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 37 54
        18 2 14 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4107 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 20 54
        21 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4124 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2194_1219 :
    rowColumnCheck integerGrams directData pair2194 1219 = true := by
  apply row_decoded_column integerGrams directData pair2194 pair1219
    1219 pair_query1219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2194 pair1219
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2194 pair1219
      54 61 21 43 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2194.permutations pair_query1219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2194 pair1219
        2194 1219 7 3 8 3 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2194 pair_query1219
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 43 61
        85 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3639 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 21 61
        82 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3661 ordered_query1468
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 21 43 54
        82 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4108 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 21 54
        85 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2194_1263 :
    rowColumnCheck integerGrams directData pair2194 1263 = true := by
  apply row_decoded_column integerGrams directData pair2194 pair1263
    1263 pair_query1263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2194 pair1263
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2194 pair1263
      54 61 22 42 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2194.permutations pair_query1263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2194 pair1263
        2194 1263 7 3 8 4 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2194 pair_query1263
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 42 61
        81 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3640 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 42 22 61
        86 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3660 ordered_query1535
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 22 42 54
        86 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4109 ordered_query2868
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 22 54
        81 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4129 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2194_1477 :
    rowColumnCheck integerGrams directData pair2194 1477 = true := by
  apply row_decoded_column integerGrams directData pair2194 pair1477
    1477 pair_query1477.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2194 pair1477
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2194 pair1477
      54 61 27 46 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2194.permutations pair_query1477.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2194 pair1477
        2194 1477 7 3 8 5 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2194 pair_query1477
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 27 46 61
        53 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3645 ordered_query3143
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 27 61
        50 2 22 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 46 54
        50 2 14 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4114 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 46 27 54
        53 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4133 ordered_query1863
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2194_1728 :
    rowColumnCheck integerGrams directData pair2194 1728 = true := by
  apply row_decoded_column integerGrams directData pair2194 pair1728
    1728 pair_query1728.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2194 pair1728
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2194 pair1728
      54 61 34 45 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2194.permutations pair_query1728.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2194 pair1728
        2194 1728 7 3 8 6 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2194 pair_query1728
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 34 45 61
        55 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3652 ordered_query3076
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 34 61
        48 2 23 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0649 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 45 54
        48 2 14 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4121 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 45 34 54
        55 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4132 ordered_query2332
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2194_2155 :
    rowColumnCheck integerGrams directData pair2194 2155 = true := by
  apply row_decoded_column integerGrams directData pair2194 pair2155
    2155 pair_query2155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2194 pair2155
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2194 pair2155
      54 61 51 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2194.permutations pair_query2155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2194 pair2155
        2194 2155 7 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2194 pair_query2155
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 51 64 61
        6 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3669 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 51 61
        1 1 27 24 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 64 54
        1 1 34 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 51 54
        6 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4151 ordered_query3471
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2194_2194 :
    rowColumnCheck integerGrams directData pair2194 2194 = true := by
  apply row_decoded_column integerGrams directData pair2194 pair2194
    2194 pair_query2194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2194 pair2194
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2194 pair2194
      54 61 54 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2194.permutations pair_query2194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2194 pair2194
        2194 2194 7 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2194 pair_query2194
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 61 61
        0 0 54 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 61 54 61
        7 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3679 ordered_query3679
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 54 61 54
        7 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4141 ordered_query4141
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 54 54
        0 0 61 54 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4141 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2195_0544 :
    rowColumnCheck integerGrams directData pair2195 544 = true := by
  apply row_decoded_column integerGrams directData pair2195 pair0544
    544 pair_query0544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2195 pair0544
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2195 pair0544
      54 62 8 44 0
      0 0 0 0
      pair_query2195.permutations pair_query0544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2195 pair0544
        2195 544 71 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2195 pair_query0544
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 8 44 62
        87 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3626 ordered_query3010
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 8 62
        16 1 27 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 44 54
        16 1 15 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 44 8 54
        87 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4198 ordered_query0590
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2195_0978 :
    rowColumnCheck integerGrams directData pair2195 978 = true := by
  apply row_decoded_column integerGrams directData pair2195 pair0978
    978 pair_query0978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2195 pair0978
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2195 pair0978
      54 62 16 42 0
      0 0 0 0
      pair_query2195.permutations pair_query0978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2195 pair0978
        2195 978 71 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2195 pair_query0978
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 42 62
        17 1 17 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 42 16 62
        86 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3660 ordered_query1134
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 16 42 54
        86 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4170 ordered_query2868
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 16 54
        17 1 35 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1407 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2195_1173 :
    rowColumnCheck integerGrams directData pair2195 1173 = true := by
  apply row_decoded_column integerGrams directData pair2195 pair1173
    1173 pair_query1173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2195 pair1173
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2195 pair1173
      54 62 20 43 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2195.permutations pair_query1173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2195 pair1173
        2195 1173 71 3 8 3 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2195 pair_query1173
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 43 62
        21 2 14 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3638 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 20 62
        82 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3661 ordered_query1402
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 20 43 54
        82 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4174 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 20 54
        21 2 26 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2195_1213 :
    rowColumnCheck integerGrams directData pair2195 1213 = true := by
  apply row_decoded_column integerGrams directData pair2195 pair1213
    1213 pair_query1213.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2195 pair1213
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2195 pair1213
      54 62 21 37 0
      0 0 0 0
      pair_query2195.permutations pair_query1213.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2195 pair1213
        2195 1213 71 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2195 pair_query1213
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 37 62
        85 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3639 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 21 62
        18 2 21 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 37 54
        18 2 15 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 21 54
        85 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2195_1262 :
    rowColumnCheck integerGrams directData pair2195 1262 = true := by
  apply row_decoded_column integerGrams directData pair2195 pair1262
    1262 pair_query1262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2195 pair1262
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2195 pair1262
      54 62 22 41 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2195.permutations pair_query1262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2195 pair1262
        2195 1262 71 3 8 4 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2195 pair_query1262
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 41 62
        81 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3640 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 22 62
        22 3 15 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3659 ordered_query1536
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 22 41 54
        22 3 9 16 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4176 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 22 54
        81 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4195 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2195_1516 :
    rowColumnCheck integerGrams directData pair2195 1516 = true := by
  apply row_decoded_column integerGrams directData pair2195 pair1516
    1516 pair_query1516.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2195 pair1516
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2195 pair1516
      54 62 28 46 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2195.permutations pair_query1516.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2195 pair1516
        2195 1516 71 3 8 5 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2195 pair_query1516
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 28 46 62
        117 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3646 ordered_query3144
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 28 62
        50 2 22 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query1938
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 28 46 54
        50 2 15 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4182 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 46 28 54
        117 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4200 ordered_query1930
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2195_1760 :
    rowColumnCheck integerGrams directData pair2195 1760 = true := by
  apply row_decoded_column integerGrams directData pair2195 pair1760
    1760 pair_query1760.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2195 pair1760
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2195 pair1760
      54 62 35 45 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2195.permutations pair_query1760.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2195 pair1760
        2195 1760 71 3 8 6 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2195 pair_query1760
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 35 45 62
        119 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3653 ordered_query3077
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 35 62
        48 2 23 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query2407
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 35 45 54
        48 2 15 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4189 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 45 35 54
        119 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4199 ordered_query2399
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2195_2170 :
    rowColumnCheck integerGrams directData pair2195 2170 = true := by
  apply row_decoded_column integerGrams directData pair2195 pair2170
    2170 pair_query2170.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2195 pair2170
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2195 pair2170
      54 62 52 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2195.permutations pair_query2170.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2195 pair2170
        2195 2170 71 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2195 pair_query2170
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 52 64 62
        70 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3670 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 52 62
        1 1 27 25 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 64 54
        1 1 35 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 52 54
        70 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4218 ordered_query3538
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2195_2195 :
    rowColumnCheck integerGrams directData pair2195 2195 = true := by
  apply row_decoded_column integerGrams directData pair2195 pair2195
    2195 pair_query2195.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2195 pair2195
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2195 pair2195
      54 62 54 62 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2195.permutations pair_query2195.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2195 pair2195
        2195 2195 71 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2195 pair_query2195
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 62 62
        0 0 54 62 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3680 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 62 54 62
        71 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3680 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 62 54
        71 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4208 ordered_query4208
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 54 54
        0 0 62 54 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4208 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2196_0770 :
    rowColumnCheck integerGrams directData pair2196 770 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair0770
    770 pair_query0770.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair0770
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair0770
      54 63 12 44 0
      0 0 0 0
      pair_query2196.permutations pair_query0770.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair0770
        2196 770 67 3 8 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query0770
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 12 44 63
        83 3 11 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3630 ordered_query3011
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 12 63
        16 1 27 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 44 54
        16 1 16 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 44 12 54
        83 3 16 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4265 ordered_query0858
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2196_0979 :
    rowColumnCheck integerGrams directData pair2196 979 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair0979
    979 pair_query0979.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair0979
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair0979
      54 63 16 43 0
      0 0 0 0
      pair_query2196.permutations pair_query0979.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair0979
        2196 979 67 3 8 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query0979
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 43 63
        17 1 17 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0706 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 16 63
        82 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3661 ordered_query1135
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 16 43 54
        82 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4237 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 16 54
        17 1 36 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1447 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2196_1172 :
    rowColumnCheck integerGrams directData pair2196 1172 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair1172
    1172 pair_query1172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair1172
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair1172
      54 63 20 42 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query2196.permutations pair_query1172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair1172
        2196 1172 67 3 8 4 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query1172
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 42 63
        21 2 14 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3638 ordered_query2877
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 42 20 63
        86 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3660 ordered_query1403
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 20 42 54
        86 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4241 ordered_query2868
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 42 20 54
        21 2 27 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4263 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_2196_1217 :
    rowColumnCheck integerGrams directData pair2196 1217 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair1217
    1217 pair_query1217.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair1217
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair1217
      54 63 21 41 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query2196.permutations pair_query1217.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair1217
        2196 1217 67 3 8 3 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query1217
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 41 63
        85 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3639 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 21 63
        22 3 15 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3659 ordered_query1470
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 21 41 54
        22 3 10 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4242 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 21 54
        85 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4262 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_2196_1258 :
    rowColumnCheck integerGrams directData pair2196 1258 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair1258
    1258 pair_query1258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair1258
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair1258
      54 63 22 37 0
      0 0 0 0
      pair_query2196.permutations pair_query1258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair1258
        2196 1258 67 3 8 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query1258
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 37 63
        81 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3640 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 22 63
        18 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 37 54
        18 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4243 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 22 54
        81 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4258 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2196_1554 :
    rowColumnCheck integerGrams directData pair2196 1554 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair1554
    1554 pair_query1554.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair1554
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair1554
      54 63 29 46 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query2196.permutations pair_query1554.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair1554
        2196 1554 67 3 8 5 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query1554
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 29 46 63
        113 3 13 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3647 ordered_query3145
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 29 63
        50 2 22 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3664 ordered_query2006
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 29 46 54
        50 2 16 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4250 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 46 29 54
        113 3 16 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4267 ordered_query1997
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0293 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_2196_1791 :
    rowColumnCheck integerGrams directData pair2196 1791 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair1791
    1791 pair_query1791.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair1791
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair1791
      54 63 36 45 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query2196.permutations pair_query1791.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair1791
        2196 1791 67 3 8 6 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query1791
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 36 45 63
        115 3 12 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3654 ordered_query3078
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 36 63
        48 2 23 7 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query2475
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 36 45 54
        48 2 16 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4257 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 45 36 54
        115 3 16 6 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4266 ordered_query2466
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_2196_2184 :
    rowColumnCheck integerGrams directData pair2196 2184 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair2184
    2184 pair_query2184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair2184
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair2184
      54 63 53 64 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query2196.permutations pair_query2184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair2184
        2196 2184 67 3 8 7 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query2184
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 53 64 63
        66 2 15 16 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3671 ordered_query4351
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 53 63
        1 1 27 26 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 64 54
        1 1 36 37 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 64 53 54
        66 2 7 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4285 ordered_query3605
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0202 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_2196_2196 :
    rowColumnCheck integerGrams directData pair2196 2196 = true := by
  apply row_decoded_column integerGrams directData pair2196 pair2196
    2196 pair_query2196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2196 pair2196
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2196 pair2196
      54 63 54 63 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query2196.permutations pair_query2196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2196 pair2196
        2196 2196 67 3 8 8 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query2196 pair_query2196
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 63 63
        0 0 54 63 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3681 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 63 54 63
        67 3 15 15 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3681 ordered_query3681
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 54 63 54
        67 3 16 16 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4275 ordered_query4275
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 54 54
        0 0 63 54 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4275 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_2197_0037 :
    rowColumnCheck integerGrams directData pair2197 37 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0037
    37 pair_query0037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0037
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0037
      54 64 0 37 0
      0 0 0 0
      pair_query2197.permutations pair_query0037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0037
        2197 37 1 1 17 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0037
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 37 64
        19 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3618 ordered_query2543
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 0 64
        18 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query0064
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 0 37 54
        18 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4288 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 37 0 54
        19 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4325 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0104 :
    rowColumnCheck integerGrams directData pair2197 104 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0104
    104 pair_query0104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0104
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0104
      54 64 1 38 0
      0 0 0 0
      pair_query2197.permutations pair_query0104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0104
        2197 104 1 1 17 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0104
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 1 38 64
        27 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3619 ordered_query2610
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 1 64
        26 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3656 ordered_query0131
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 1 38 54
        26 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4289 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 38 1 54
        27 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4326 ordered_query0121
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0170 :
    rowColumnCheck integerGrams directData pair2197 170 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0170
    170 pair_query0170.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0170
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0170
      54 64 2 39 0
      0 0 0 0
      pair_query2197.permutations pair_query0170.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0170
        2197 170 1 1 17 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0170
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 2 39 64
        155 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3620 ordered_query2677
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 2 64
        154 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3657 ordered_query0198
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 2 39 54
        154 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4290 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 39 2 54
        155 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4327 ordered_query0188
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0235 :
    rowColumnCheck integerGrams directData pair2197 235 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0235
    235 pair_query0235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0235
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0235
      54 64 3 40 0
      0 0 0 0
      pair_query2197.permutations pair_query0235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0235
        2197 235 1 1 17 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0235
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 3 40 64
        147 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3621 ordered_query2744
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 3 64
        146 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3658 ordered_query0265
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 3 40 54
        146 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4291 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 40 3 54
        147 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4328 ordered_query0255
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0299 :
    rowColumnCheck integerGrams directData pair2197 299 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0299
    299 pair_query0299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0299
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0299
      54 64 4 41 0
      0 0 0 0
      pair_query2197.permutations pair_query0299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0299
        2197 299 1 1 17 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0299
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 4 41 64
        23 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3622 ordered_query2811
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 4 64
        22 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3659 ordered_query0332
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 4 41 54
        22 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4292 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 41 4 54
        23 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4329 ordered_query0322
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2197_0542 :
    rowColumnCheck integerGrams directData pair2197 542 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0542
    542 pair_query0542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0542
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0542
      54 64 8 42 0
      0 0 0 0
      pair_query2197.permutations pair_query0542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0542
        2197 542 1 1 17 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0542
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 8 42 64
        87 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3626 ordered_query2878
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 42 8 64
        86 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3660 ordered_query0600
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 8 42 54
        86 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4296 ordered_query2868
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 42 8 54
        87 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4330 ordered_query0590
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0769 :
    rowColumnCheck integerGrams directData pair2197 769 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0769
    769 pair_query0769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0769
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0769
      54 64 12 43 0
      0 0 0 0
      pair_query2197.permutations pair_query0769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0769
        2197 769 1 1 17 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0769
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 12 43 64
        83 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3630 ordered_query2945
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 12 64
        82 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3661 ordered_query0868
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 12 43 54
        82 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4300 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 43 12 54
        83 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4331 ordered_query0858
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_0980 :
    rowColumnCheck integerGrams directData pair2197 980 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair0980
    980 pair_query0980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair0980
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair0980
      54 64 16 44 0
      0 0 0 0
      pair_query2197.permutations pair_query0980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair0980
        2197 980 1 1 17 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query0980
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 44 64
        17 1 17 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 16 64
        16 1 27 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 44 54
        16 1 17 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4304 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0717 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 16 54
        17 1 37 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1487 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_1310 :
    rowColumnCheck integerGrams directData pair2197 1310 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair1310
    1310 pair_query1310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair1310
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair1310
      54 64 23 45 0
      0 0 0 0
      pair_query2197.permutations pair_query1310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair1310
        2197 1310 1 1 17 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query1310
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 45 64
        49 2 19 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query3079
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 23 64
        48 2 23 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query1605
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 23 45 54
        48 2 19 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4311 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 45 23 54
        49 2 27 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4333 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_1591 :
    rowColumnCheck integerGrams directData pair2197 1591 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair1591
    1591 pair_query1591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair1591
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair1591
      54 64 30 46 0
      0 0 0 0
      pair_query2197.permutations pair_query1591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair1591
        2197 1591 1 1 17 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query1591
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 46 64
        51 2 18 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query3146
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 30 64
        50 2 22 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3664 ordered_query2074
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 30 46 54
        50 2 18 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4318 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 46 30 54
        51 2 26 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4334 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2197_2078 :
    rowColumnCheck integerGrams directData pair2197 2078 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair2078
    2078 pair_query2078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair2078
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair2078
      54 64 47 57 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query2197.permutations pair_query2078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair2078
        2197 2078 1 1 17 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query2078
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 57 64
        2 1 18 9 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query3665 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 47 64
        3 2 21 20 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query3675 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 57 54
        3 2 25 24 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query4335 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 47 54
        2 1 19 8 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query4345 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0768 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_2197_2098 :
    rowColumnCheck integerGrams directData pair2197 2098 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair2098
    2098 pair_query2098.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair2098
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair2098
      54 64 48 58 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2197.permutations pair_query2098.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair2098
        2197 2098 1 1 17 11 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query2098
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 48 58 64
        10 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3666 ordered_query3950
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 58 48 64
        11 3 15 14 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3676 ordered_query3280
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 48 58 54
        11 3 17 16 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4336 ordered_query3940
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 58 48 54
        10 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4346 ordered_query3270
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2197_2117 :
    rowColumnCheck integerGrams directData pair2197 2117 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair2117
    2117 pair_query2117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair2117
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair2117
      54 64 49 59 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2197.permutations pair_query2117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair2117
        2197 2117 1 1 17 12 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query2117
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 59 64
        138 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3667 ordered_query4017
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 59 49 64
        139 3 15 14 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3677 ordered_query3347
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 49 59 54
        139 3 17 16 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4337 ordered_query4007
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 59 49 54
        138 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4347 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2197_2135 :
    rowColumnCheck integerGrams directData pair2197 2135 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair2135
    2135 pair_query2135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair2135
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair2135
      54 64 50 60 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2197.permutations pair_query2135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair2135
        2197 2135 1 1 17 13 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query2135
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 50 60 64
        130 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3668 ordered_query4084
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 60 50 64
        131 3 15 14 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3678 ordered_query3414
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 50 60 54
        131 3 17 16 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4338 ordered_query4074
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 60 50 54
        130 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4348 ordered_query3404
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2197_2152 :
    rowColumnCheck integerGrams directData pair2197 2152 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair2152
    2152 pair_query2152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair2152
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair2152
      54 64 51 61 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2197.permutations pair_query2152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair2152
        2197 2152 1 1 17 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query2152
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 51 61 64
        6 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3669 ordered_query4151
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 61 51 64
        7 3 15 14 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3679 ordered_query3481
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 51 61 54
        7 3 17 16 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4339 ordered_query4141
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 61 51 54
        6 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4349 ordered_query3471
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2197_2168 :
    rowColumnCheck integerGrams directData pair2197 2168 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair2168
    2168 pair_query2168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair2168
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair2168
      54 64 52 62 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2197.permutations pair_query2168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair2168
        2197 2168 1 1 17 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query2168
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 52 62 64
        70 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3670 ordered_query4218
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 62 52 64
        71 3 15 14 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3680 ordered_query3548
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 52 62 54
        71 3 17 16 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4340 ordered_query4208
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 62 52 54
        70 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4350 ordered_query3538
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_2197_2183 :
    rowColumnCheck integerGrams directData pair2197 2183 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair2183
    2183 pair_query2183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair2183
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair2183
      54 64 53 63 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query2197.permutations pair_query2183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair2183
        2197 2183 1 1 17 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query2183
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 53 63 64
        66 2 15 7 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query3671 ordered_query4285
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 63 53 64
        67 3 15 14 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query3681 ordered_query3615
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 53 63 54
        67 3 17 16 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query4341 ordered_query4275
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 63 53 54
        66 2 16 6 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query4351 ordered_query3605
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0454 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2197_2197 :
    rowColumnCheck integerGrams directData pair2197 2197 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair2197
    2197 pair_query2197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair2197
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair2197
      54 64 54 64 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query2197.permutations pair_query2197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair2197
        2197 2197 1 1 17 17 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query2197
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 64 64
        0 0 54 64 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 54 64
        1 1 27 27 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 64 54
        1 1 37 37 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 54 54
        0 0 64 54 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4342 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_2197_2210 :
    rowColumnCheck integerGrams directData pair2197 2210 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair2210
    2210 pair_query2210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair2210
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair2210
      54 64 55 65 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2197.permutations pair_query2210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair2210
        2197 2210 1 1 17 18 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query2210
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 65 64
        32 1 38 29 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3673 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 55 64
        33 2 23 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3683 ordered_query3749
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 55 65 54
        33 2 27 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4343 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 55 54
        32 1 39 28 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4353 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1588 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2197_2222 :
    rowColumnCheck integerGrams directData pair2197 2222 = true := by
  apply row_decoded_column integerGrams directData pair2197 pair2222
    2222 pair_query2222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2197 pair2222
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2197 pair2222
      54 64 56 66 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query2197.permutations pair_query2222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2197 pair2222
        2197 2222 1 1 17 19 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query2197 pair_query2222
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 66 64
        34 1 28 39 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 56 64
        35 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query3684 ordered_query3816
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 56 66 54
        35 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query4344 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 56 54
        34 1 29 38 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query4354 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1198 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_2198_0046 :
    rowColumnCheck integerGrams directData pair2198 46 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair0046
    46 pair_query0046.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair0046
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair0046
      54 65 0 46 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query2198.permutations pair_query0046.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair0046
        2198 46 33 2 13 0 14
        (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query0046
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 46 65
        19 2 17 23 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3618 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 0 65
        50 2 22 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query3664 ordered_query0065
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 0 46 54
        50 2 17 27 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query4355 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 0 54
        19 2 26 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query4401 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_2198_0981 :
    rowColumnCheck integerGrams directData pair2198 981 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair0981
    981 pair_query0981.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair0981
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair0981
      54 65 16 45 0
      0 0 0 0
      pair_query2198.permutations pair_query0981.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair0981
        2198 981 33 2 13 9 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query0981
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 45 65
        17 1 17 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 16 65
        48 2 23 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query1137
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 16 45 54
        48 2 18 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4371 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 16 54
        17 1 38 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1527 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2198_1309 :
    rowColumnCheck integerGrams directData pair2198 1309 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair1309
    1309 pair_query1309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair1309
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair1309
      54 65 23 44 0
      0 0 0 0
      pair_query2198.permutations pair_query1309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair1309
        2198 1309 33 2 13 8 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query1309
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 44 65
        49 2 19 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query3013
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 23 65
        16 1 27 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 44 54
        16 1 18 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4378 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 44 23 54
        49 2 26 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4399 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2198_1582 :
    rowColumnCheck integerGrams directData pair2198 1582 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair1582
    1582 pair_query1582.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair1582
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair1582
      54 65 30 37 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query2198.permutations pair_query1582.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair1582
        2198 1582 33 2 13 1 14
        (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query1582
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 37 65
        51 2 18 20 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3648 ordered_query2544
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 30 65
        18 2 21 9 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3655 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 37 54
        18 2 18 24 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query4385 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 37 30 54
        51 2 25 9 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query4392 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_2198_1619 :
    rowColumnCheck integerGrams directData pair2198 1619 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair1619
    1619 pair_query1619.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair1619
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair1619
      54 65 31 38 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2198.permutations pair_query1619.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair1619
        2198 1619 33 2 13 2 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query1619
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 31 38 65
        59 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3649 ordered_query2611
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 31 65
        26 3 15 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3656 ordered_query2142
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 31 38 54
        26 3 12 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4386 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 38 31 54
        59 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4393 ordered_query2131
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2198_1655 :
    rowColumnCheck integerGrams directData pair2198 1655 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair1655
    1655 pair_query1655.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair1655
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair1655
      54 65 32 39 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2198.permutations pair_query1655.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair1655
        2198 1655 33 2 13 3 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query1655
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 39 65
        187 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3650 ordered_query2678
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 32 65
        154 3 15 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3657 ordered_query2209
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 32 39 54
        154 3 12 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4387 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 39 32 54
        187 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4394 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2198_1690 :
    rowColumnCheck integerGrams directData pair2198 1690 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair1690
    1690 pair_query1690.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair1690
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair1690
      54 65 33 40 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2198.permutations pair_query1690.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair1690
        2198 1690 33 2 13 4 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query1690
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 40 65
        179 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3651 ordered_query2745
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 33 65
        146 3 15 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3658 ordered_query2276
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 33 40 54
        146 3 12 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4388 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 40 33 54
        179 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4395 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2198_1724 :
    rowColumnCheck integerGrams directData pair2198 1724 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair1724
    1724 pair_query1724.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair1724
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair1724
      54 65 34 41 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2198.permutations pair_query1724.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair1724
        2198 1724 33 2 13 5 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query1724
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 34 41 65
        55 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3652 ordered_query2812
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 34 65
        22 3 15 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3659 ordered_query2343
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 34 41 54
        22 3 12 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4389 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 41 34 54
        55 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4396 ordered_query2332
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2198_1757 :
    rowColumnCheck integerGrams directData pair2198 1757 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair1757
    1757 pair_query1757.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair1757
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair1757
      54 65 35 42 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2198.permutations pair_query1757.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair1757
        2198 1757 33 2 13 6 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query1757
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 35 42 65
        119 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3653 ordered_query2879
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 42 35 65
        86 3 15 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3660 ordered_query2410
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 35 42 54
        86 3 12 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4390 ordered_query2868
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 42 35 54
        119 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4397 ordered_query2399
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2198_1789 :
    rowColumnCheck integerGrams directData pair2198 1789 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair1789
    1789 pair_query1789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair1789
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair1789
      54 65 36 43 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query2198.permutations pair_query1789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair1789
        2198 1789 33 2 13 7 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query1789
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 36 43 65
        115 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3654 ordered_query2946
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 36 65
        82 3 15 6 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3661 ordered_query2477
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 36 43 54
        82 3 12 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4391 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 43 36 54
        115 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4398 ordered_query2466
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_2198_2087 :
    rowColumnCheck integerGrams directData pair2198 2087 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair2087
    2087 pair_query2087.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair2087
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair2087
      54 65 47 66 0
      0 0 0 0
      pair_query2198.permutations pair_query2087.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair2087
        2198 2087 33 2 13 10 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query2087
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 66 65
        2 1 18 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3665 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0759 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 47 65
        35 2 22 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3684 ordered_query3214
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 47 66 54
        35 2 25 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4402 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 47 54
        2 1 29 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1168 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2198_2198 :
    rowColumnCheck integerGrams directData pair2198 2198 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair2198
    2198 pair_query2198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair2198
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair2198
      54 65 54 65 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2198.permutations pair_query2198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair2198
        2198 2198 33 2 13 13 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query2198
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 65 65
        0 0 54 65 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 54 65
        33 2 23 23 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3683 ordered_query3683
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 54 65 54
        33 2 26 26 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query4409 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 54 54
        0 0 65 54 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4409 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_2198_2209 :
    rowColumnCheck integerGrams directData pair2198 2209 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair2209
    2209 pair_query2209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair2209
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair2209
      54 65 55 64 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2198.permutations pair_query2209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair2209
        2198 2209 33 2 13 12 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query2209
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 64 65
        32 1 38 39 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3673 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 55 65
        1 1 27 28 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 64 54
        1 1 38 37 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4410 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 55 54
        32 1 29 28 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4419 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1188 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_2198_2213 :
    rowColumnCheck integerGrams directData pair2198 2213 = true := by
  apply row_decoded_column integerGrams directData pair2198 pair2213
    2213 pair_query2213.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2198 pair2213
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2198 pair2213
      54 65 56 57 0
      0 0 0 0
      pair_query2198.permutations pair_query2213.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2198 pair2213
        2198 2213 33 2 13 11 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2198 pair_query2213
        holo_map033 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 57 65
        34 1 28 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 56 65
        3 2 21 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 57 54
        3 2 26 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 56 54
        34 1 19 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4412 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0798 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2199_0045 :
    rowColumnCheck integerGrams directData pair2199 45 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair0045
    45 pair_query0045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair0045
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair0045
      54 66 0 45 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query2199.permutations pair_query0045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair0045
        2199 45 35 2 12 0 14
        (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query0045
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 45 66
        19 2 17 22 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3618 ordered_query3081
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 0 66
        48 2 23 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query3663 ordered_query0066
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 0 45 54
        48 2 17 26 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query4422 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 45 0 54
        19 2 27 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query4467 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_2199_0982 :
    rowColumnCheck integerGrams directData pair2199 982 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair0982
    982 pair_query0982.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair0982
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair0982
      54 66 16 46 0
      0 0 0 0
      pair_query2199.permutations pair_query0982.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair0982
        2199 982 35 2 12 8 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query0982
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 46 66
        17 1 17 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3634 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 16 66
        50 2 22 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3664 ordered_query1138
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 16 46 54
        50 2 19 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4438 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 16 54
        17 1 39 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1567 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2199_1302 :
    rowColumnCheck integerGrams directData pair2199 1302 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair1302
    1302 pair_query1302.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair1302
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair1302
      54 66 23 37 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query2199.permutations pair_query1302.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair1302
        2199 1302 35 2 12 1 14
        (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query1302
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 37 66
        49 2 19 20 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query2545
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 23 66
        18 2 21 8 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query1607
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 23 37 54
        18 2 19 24 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query4445 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 37 23 54
        49 2 25 8 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query4459 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_2199_1346 :
    rowColumnCheck integerGrams directData pair2199 1346 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair1346
    1346 pair_query1346.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair1346
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair1346
      54 66 24 38 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2199.permutations pair_query1346.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair1346
        2199 1346 35 2 12 2 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query1346
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 24 38 66
        57 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3642 ordered_query2612
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 38 24 66
        26 3 15 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3656 ordered_query1674
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 24 38 54
        26 3 13 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4446 ordered_query2600
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 38 24 54
        57 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4460 ordered_query1662
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2199_1389 :
    rowColumnCheck integerGrams directData pair2199 1389 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair1389
    1389 pair_query1389.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair1389
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair1389
      54 66 25 39 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2199.permutations pair_query1389.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair1389
        2199 1389 35 2 12 3 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query1389
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 25 39 66
        185 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3643 ordered_query2679
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 39 25 66
        154 3 15 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3657 ordered_query1741
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 25 39 54
        154 3 13 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4447 ordered_query2667
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 39 25 54
        185 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4461 ordered_query1729
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2199_1431 :
    rowColumnCheck integerGrams directData pair2199 1431 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair1431
    1431 pair_query1431.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair1431
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair1431
      54 66 26 40 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2199.permutations pair_query1431.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair1431
        2199 1431 35 2 12 4 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query1431
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 26 40 66
        177 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3644 ordered_query2746
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 40 26 66
        146 3 15 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3658 ordered_query1808
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 26 40 54
        146 3 13 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4448 ordered_query2734
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 40 26 54
        177 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4462 ordered_query1796
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2199_1472 :
    rowColumnCheck integerGrams directData pair2199 1472 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair1472
    1472 pair_query1472.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair1472
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair1472
      54 66 27 41 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2199.permutations pair_query1472.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair1472
        2199 1472 35 2 12 5 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query1472
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 27 41 66
        53 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3645 ordered_query2813
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 27 66
        22 3 15 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3659 ordered_query1875
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 27 41 54
        22 3 13 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4449 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 41 27 54
        53 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4463 ordered_query1863
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2199_1512 :
    rowColumnCheck integerGrams directData pair2199 1512 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair1512
    1512 pair_query1512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair1512
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair1512
      54 66 28 42 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2199.permutations pair_query1512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair1512
        2199 1512 35 2 12 6 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query1512
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 28 42 66
        117 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3646 ordered_query2880
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 42 28 66
        86 3 15 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3660 ordered_query1942
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 28 42 54
        86 3 13 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4450 ordered_query2868
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 42 28 54
        117 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4464 ordered_query1930
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2199_1551 :
    rowColumnCheck integerGrams directData pair2199 1551 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair1551
    1551 pair_query1551.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair1551
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair1551
      54 66 29 43 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query2199.permutations pair_query1551.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair1551
        2199 1551 35 2 12 7 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query1551
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 29 43 66
        113 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3647 ordered_query2947
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 29 66
        82 3 15 5 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3661 ordered_query2009
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 29 43 54
        82 3 13 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4451 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 43 29 54
        113 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4465 ordered_query1997
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_2199_1589 :
    rowColumnCheck integerGrams directData pair2199 1589 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair1589
    1589 pair_query1589.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair1589
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair1589
      54 66 30 44 0
      0 0 0 0
      pair_query2199.permutations pair_query1589.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair1589
        2199 1589 35 2 12 9 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query1589
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 44 66
        51 2 18 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query3014
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 30 66
        16 1 27 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 44 54
        16 1 19 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4452 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0797 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 44 30 54
        51 2 27 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4466 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2199_2086 :
    rowColumnCheck integerGrams directData pair2199 2086 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair2086
    2086 pair_query2086.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair2086
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair2086
      54 66 47 65 0
      0 0 0 0
      pair_query2199.permutations pair_query2086.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair2086
        2199 2086 35 2 12 10 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query2086
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 65 66
        2 1 18 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3665 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 65 47 66
        33 2 23 20 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3683 ordered_query3215
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 47 65 54
        33 2 25 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4469 ordered_query4409
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 47 54
        2 1 39 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1568 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2199_2199 :
    rowColumnCheck integerGrams directData pair2199 2199 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair2199
    2199 pair_query2199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair2199
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair2199
      54 66 54 66 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query2199.permutations pair_query2199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair2199
        2199 2199 35 2 12 12 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query2199
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 66 66
        0 0 54 66 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 66 54 66
        35 2 22 22 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query3684 ordered_query3684
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 54 66 54
        35 2 27 27 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query4476 ordered_query4476
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 54 54
        0 0 66 54 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4476 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_2199_2202 :
    rowColumnCheck integerGrams directData pair2199 2202 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair2202
    2202 pair_query2202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair2202
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair2202
      54 66 55 57 0
      0 0 0 0
      pair_query2199.permutations pair_query2202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair2202
        2199 2202 35 2 12 11 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query2202
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 57 66
        32 1 38 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3673 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 55 66
        3 2 21 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query3751
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 55 57 54
        3 2 27 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4477 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 55 54
        32 1 19 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4479 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0788 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2199_2220 :
    rowColumnCheck integerGrams directData pair2199 2220 = true := by
  apply row_decoded_column integerGrams directData pair2199 pair2220
    2220 pair_query2220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2199 pair2220
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2199 pair2220
      54 66 56 64 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query2199.permutations pair_query2220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2199 pair2220
        2199 2220 35 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query2199 pair_query2220
        holo_map035 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 64 66
        34 1 28 29 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3674 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 56 66
        1 1 27 29 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query3682 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 64 54
        1 1 39 37 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4478 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 56 54
        34 1 39 38 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query4486 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1598 (by decide +kernel))
  · exact scalar056_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
