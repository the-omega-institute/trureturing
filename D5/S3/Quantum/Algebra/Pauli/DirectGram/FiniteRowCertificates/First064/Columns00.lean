/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First064/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2272_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First064/Columns00.coefficient_2272_0000
   digest: Exact coefficient_2272_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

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

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
