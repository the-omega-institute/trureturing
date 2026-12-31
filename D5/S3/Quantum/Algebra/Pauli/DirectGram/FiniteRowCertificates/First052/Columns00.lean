/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2158_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052/Columns00.coefficient_2158_0000
   digest: Exact coefficient_2158_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2158_0000 :
    rowColumnCheck integerGrams directData pair2158 0 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0000
      52 52 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query2158.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0000
        2158 0 0 0 52 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 0 0 52
        85 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query3484 ordered_query0052
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_2158_0067 :
    rowColumnCheck integerGrams directData pair2158 67 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0067
      52 52 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2158.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0067
        2158 67 0 0 52 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 1 1 52
        93 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3485 ordered_query0119
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2158_0133 :
    rowColumnCheck integerGrams directData pair2158 133 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0133
      52 52 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2158.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0133
        2158 133 0 0 52 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 2 2 52
        221 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3486 ordered_query0186
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2158_0198 :
    rowColumnCheck integerGrams directData pair2158 198 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0198
      52 52 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query2158.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0198
        2158 198 0 0 52 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 3 3 52
        213 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query3487 ordered_query0253
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_2158_0262 :
    rowColumnCheck integerGrams directData pair2158 262 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0262
      52 52 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query2158.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0262
        2158 262 0 0 52 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 4 4 52
        81 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query3488 ordered_query0320
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_2158_0325 :
    rowColumnCheck integerGrams directData pair2158 325 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0325
      52 52 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0325
        2158 325 0 0 52 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 5 5 52
        89 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3489 ordered_query0387
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_0387 :
    rowColumnCheck integerGrams directData pair2158 387 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0387
      52 52 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0387
        2158 387 0 0 52 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 6 6 52
        217 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3490 ordered_query0454
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_0448 :
    rowColumnCheck integerGrams directData pair2158 448 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0448
      52 52 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query2158.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0448
        2158 448 0 0 52 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 7 7 52
        209 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query3491 ordered_query0521
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_2158_0508 :
    rowColumnCheck integerGrams directData pair2158 508 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0508
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0508
      52 52 8 8 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query2158.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0508
        2158 508 0 0 52 8 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 8 52
        17 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query3492 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_2158_0567 :
    rowColumnCheck integerGrams directData pair2158 567 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0567
      52 52 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0567
        2158 567 0 0 52 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3493 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 9 9 52
        25 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3493 ordered_query0655
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_0625 :
    rowColumnCheck integerGrams directData pair2158 625 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0625
      52 52 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0625
        2158 625 0 0 52 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 10 10 52
        153 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3494 ordered_query0722
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_2158_0682 :
    rowColumnCheck integerGrams directData pair2158 682 = true := by
  apply row_decoded_column integerGrams directData pair2158 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2158 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair2158 pair0682
      52 52 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query2158.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2158 pair0682
        2158 682 0 0 52 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query2158 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_3495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 11 11 52
        145 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query3495 ordered_query0789
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
