/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First064/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First064/ColumnBatches/Batch000.coefficient_2272_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2272_0000 :
    rowColumnCheck integerGrams directData pair2272 0 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0000
      64 64 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2272.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0000
        2272 0 0 0 64 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 0 0 64
        18 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query4288 ordered_query0064
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2272_0067 :
    rowColumnCheck integerGrams directData pair2272 67 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0067
      64 64 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2272.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0067
        2272 67 0 0 64 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 1 1 64
        26 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4289 ordered_query0131
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2272_0133 :
    rowColumnCheck integerGrams directData pair2272 133 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0133
      64 64 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2272.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0133
        2272 133 0 0 64 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 2 2 64
        154 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4290 ordered_query0198
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2272_0198 :
    rowColumnCheck integerGrams directData pair2272 198 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0198
      64 64 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2272.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0198
        2272 198 0 0 64 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 3 3 64
        146 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4291 ordered_query0265
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2272_0262 :
    rowColumnCheck integerGrams directData pair2272 262 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0262
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0262
      64 64 4 4 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2272.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0262
        2272 262 0 0 64 4 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 4 4 64
        22 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4292 ordered_query0332
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2272_0325 :
    rowColumnCheck integerGrams directData pair2272 325 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0325
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0325
      64 64 5 5 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2272.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0325
        2272 325 0 0 64 5 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 5 5 64
        30 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4293 ordered_query0399
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2272_0387 :
    rowColumnCheck integerGrams directData pair2272 387 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0387
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0387
      64 64 6 6 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2272.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0387
        2272 387 0 0 64 6 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 6 6 64
        158 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4294 ordered_query0466
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2272_0448 :
    rowColumnCheck integerGrams directData pair2272 448 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0448
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0448
      64 64 7 7 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2272.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0448
        2272 448 0 0 64 7 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 7 7 64
        150 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4295 ordered_query0533
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2272_0508 :
    rowColumnCheck integerGrams directData pair2272 508 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0508
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0508
      64 64 8 8 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2272.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0508
        2272 508 0 0 64 8 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 8 8 64
        86 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4296 ordered_query0600
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2272_0567 :
    rowColumnCheck integerGrams directData pair2272 567 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0567
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0567
      64 64 9 9 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2272.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0567
        2272 567 0 0 64 9 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 9 9 64
        94 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4297 ordered_query0667
        mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2272_0625 :
    rowColumnCheck integerGrams directData pair2272 625 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0625
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0625
      64 64 10 10 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2272.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0625
        2272 625 0 0 64 10 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 10 10 64
        222 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4298 ordered_query0734
        mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2272_0682 :
    rowColumnCheck integerGrams directData pair2272 682 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0682
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0682
      64 64 11 11 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2272.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0682
        2272 682 0 0 64 11 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 11 11 64
        214 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4299 ordered_query0801
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2272_0738 :
    rowColumnCheck integerGrams directData pair2272 738 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0738
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0738
      64 64 12 12 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2272.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0738
        2272 738 0 0 64 12 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 12 12 64
        82 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query4300 ordered_query0868
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2272_0793 :
    rowColumnCheck integerGrams directData pair2272 793 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0793
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0793
      64 64 13 13 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2272.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0793
        2272 793 0 0 64 13 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 13 13 64
        90 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4301 ordered_query0935
        mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2272_0847 :
    rowColumnCheck integerGrams directData pair2272 847 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0847
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0847
      64 64 14 14 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2272.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0847
        2272 847 0 0 64 14 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 14 14 64
        218 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4302 ordered_query1002
        mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2272_0900 :
    rowColumnCheck integerGrams directData pair2272 900 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0900
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0900
      64 64 15 15 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query2272.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0900
        2272 900 0 0 64 15 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 15 15 64
        210 4 5 0 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query4303 ordered_query1069
        mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0030 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_2272_0952 :
    rowColumnCheck integerGrams directData pair2272 952 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair0952
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair0952
      64 64 16 16 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2272.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair0952
        2272 952 0 0 64 16 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 16 64
        16 1 17 7 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query4304 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0687 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2272_1003 :
    rowColumnCheck integerGrams directData pair2272 1003 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1003
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1003
      64 64 17 17 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2272.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1003
        2272 1003 0 0 64 17 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 17 17 64
        24 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4305 ordered_query1203
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2272_1053 :
    rowColumnCheck integerGrams directData pair2272 1053 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1053
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1053
      64 64 18 18 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2272.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1053
        2272 1053 0 0 64 18 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 18 18 64
        152 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4306 ordered_query1270
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2272_1102 :
    rowColumnCheck integerGrams directData pair2272 1102 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1102
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1102
      64 64 19 19 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2272.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1102
        2272 1102 0 0 64 19 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 19 19 64
        144 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4307 ordered_query1337
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2272_1150 :
    rowColumnCheck integerGrams directData pair2272 1150 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1150
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1150
      64 64 20 20 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2272.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1150
        2272 1150 0 0 64 20 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 20 20 64
        20 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4308 ordered_query1404
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2272_1197 :
    rowColumnCheck integerGrams directData pair2272 1197 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1197
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1197
      64 64 21 21 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2272.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1197
        2272 1197 0 0 64 21 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 21 21 64
        84 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4309 ordered_query1471
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2272_1243 :
    rowColumnCheck integerGrams directData pair2272 1243 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1243
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1243
      64 64 22 22 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2272.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1243
        2272 1243 0 0 64 22 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 22 22 64
        80 2 14 5 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query4310 ordered_query1538
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0397 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2272_1288 :
    rowColumnCheck integerGrams directData pair2272 1288 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1288
      64 64 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2272.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1288
        2272 1288 0 0 64 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 23 23 64
        48 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4311 ordered_query1605
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2272_1332 :
    rowColumnCheck integerGrams directData pair2272 1332 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1332
      64 64 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1332
        2272 1332 0 0 64 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 24 24 64
        56 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4312 ordered_query1672
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1375 :
    rowColumnCheck integerGrams directData pair2272 1375 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1375
      64 64 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1375
        2272 1375 0 0 64 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 25 25 64
        184 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4313 ordered_query1739
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1417 :
    rowColumnCheck integerGrams directData pair2272 1417 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1417
      64 64 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1417
        2272 1417 0 0 64 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 26 26 64
        176 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4314 ordered_query1806
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1458 :
    rowColumnCheck integerGrams directData pair2272 1458 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1458
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1458
      64 64 27 27 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1458
        2272 1458 0 0 64 27 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 27 27 64
        52 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4315 ordered_query1873
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1498 :
    rowColumnCheck integerGrams directData pair2272 1498 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1498
      64 64 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1498
        2272 1498 0 0 64 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 28 28 64
        116 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4316 ordered_query1940
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1537 :
    rowColumnCheck integerGrams directData pair2272 1537 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1537
      64 64 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1537
        2272 1537 0 0 64 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 29 29 64
        112 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4317 ordered_query2007
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1575 :
    rowColumnCheck integerGrams directData pair2272 1575 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1575
      64 64 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2272.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1575
        2272 1575 0 0 64 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 30 30 64
        50 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query4318 ordered_query2074
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2272_1612 :
    rowColumnCheck integerGrams directData pair2272 1612 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1612
      64 64 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1612
        2272 1612 0 0 64 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 31 31 64
        58 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4319 ordered_query2141
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1648 :
    rowColumnCheck integerGrams directData pair2272 1648 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1648
      64 64 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1648
        2272 1648 0 0 64 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 32 32 64
        186 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4320 ordered_query2208
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2272_1683 :
    rowColumnCheck integerGrams directData pair2272 1683 = true := by
  apply row_decoded_column integerGrams directData pair2272 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2272 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2272 pair1683
      64 64 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query2272.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2272 pair1683
        2272 1683 0 0 64 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2272 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_4321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 33 33 64
        178 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query4321 ordered_query2275
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
