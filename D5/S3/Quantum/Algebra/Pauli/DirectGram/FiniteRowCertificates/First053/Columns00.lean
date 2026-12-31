/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First053/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2173_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First053/Columns00.coefficient_2173_0000
   digest: Exact coefficient_2173_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2173_0000 :
    rowColumnCheck integerGrams directData pair2173 0 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0000
      53 53 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2173.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0000
        2173 0 0 0 53 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 0 0 53
        81 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3551 ordered_query0053
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2173_0067 :
    rowColumnCheck integerGrams directData pair2173 67 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0067
      53 53 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2173.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0067
        2173 67 0 0 53 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 1 1 53
        89 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3552 ordered_query0120
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2173_0133 :
    rowColumnCheck integerGrams directData pair2173 133 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0133
      53 53 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2173.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0133
        2173 133 0 0 53 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 2 2 53
        217 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3553 ordered_query0187
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2173_0198 :
    rowColumnCheck integerGrams directData pair2173 198 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0198
      53 53 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2173.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0198
        2173 198 0 0 53 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 3 3 53
        209 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3554 ordered_query0254
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2173_0262 :
    rowColumnCheck integerGrams directData pair2173 262 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0262
      53 53 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2173.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0262
        2173 262 0 0 53 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 4 4 53
        85 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3555 ordered_query0321
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2173_0325 :
    rowColumnCheck integerGrams directData pair2173 325 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0325
      53 53 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0325
        2173 325 0 0 53 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 5 5 53
        93 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3556 ordered_query0388
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_0387 :
    rowColumnCheck integerGrams directData pair2173 387 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0387
      53 53 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0387
        2173 387 0 0 53 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 6 6 53
        221 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3557 ordered_query0455
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_0448 :
    rowColumnCheck integerGrams directData pair2173 448 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0448
      53 53 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0448
        2173 448 0 0 53 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 7 7 53
        213 3 13 5 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3558 ordered_query0522
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_0508 :
    rowColumnCheck integerGrams directData pair2173 508 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0508
      53 53 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2173.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0508
        2173 508 0 0 53 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 8 8 53
        21 2 19 8 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3559 ordered_query0589
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2173_0567 :
    rowColumnCheck integerGrams directData pair2173 567 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0567
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0567
      53 53 9 9 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0567
        2173 567 0 0 53 9 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 9 9 53
        29 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3560 ordered_query0656
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_0625 :
    rowColumnCheck integerGrams directData pair2173 625 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0625
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0625
      53 53 10 10 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0625
        2173 625 0 0 53 10 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 10 10 53
        157 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3561 ordered_query0723
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2173_0682 :
    rowColumnCheck integerGrams directData pair2173 682 = true := by
  apply row_decoded_column integerGrams directData pair2173 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2173 pair0682
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2173 pair0682
      53 53 11 11 234991000459037721666828060
      23630461384664711678333171940
      pair_query2173.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2173 pair0682
        2173 682 0 0 53 11 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2173 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 11 11 53
        149 3 13 5 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3562 ordered_query0790
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0239 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
