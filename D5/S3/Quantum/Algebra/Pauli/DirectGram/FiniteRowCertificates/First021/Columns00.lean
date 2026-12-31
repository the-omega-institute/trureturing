/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/Columns00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_1197_0000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/Columns00.coefficient_1197_0000
   digest: Exact coefficient_1197_0000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1197_0000 :
    rowColumnCheck integerGrams directData pair1197 0 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0000
      21 21 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1197.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0000
        1197 0 0 0 21 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 0 21
        70 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1197_0067 :
    rowColumnCheck integerGrams directData pair1197 67 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0067
      21 21 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1197.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0067
        1197 67 0 0 21 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 1 21
        78 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1408 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1197_0133 :
    rowColumnCheck integerGrams directData pair1197 133 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0133
      21 21 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1197.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0133
        1197 133 0 0 21 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 2 21
        206 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1409 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1197_0198 :
    rowColumnCheck integerGrams directData pair1197 198 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0198
      21 21 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1197.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0198
        1197 198 0 0 21 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 3 21
        198 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1410 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1197_0262 :
    rowColumnCheck integerGrams directData pair1197 262 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0262
      21 21 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1197.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0262
        1197 262 0 0 21 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 4 21
        66 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1197_0325 :
    rowColumnCheck integerGrams directData pair1197 325 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0325
      21 21 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0325
        1197 325 0 0 21 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 5 5 21
        74 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1412 ordered_query0356
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0387 :
    rowColumnCheck integerGrams directData pair1197 387 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0387
      21 21 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0387
        1197 387 0 0 21 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 6 6 21
        202 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1413 ordered_query0423
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0448 :
    rowColumnCheck integerGrams directData pair1197 448 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0448
      21 21 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0448
        1197 448 0 0 21 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 7 7 21
        194 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1414 ordered_query0490
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0508 :
    rowColumnCheck integerGrams directData pair1197 508 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0508
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0508
      21 21 8 8 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1197.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0508
        1197 508 0 0 21 8 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 8 21
        2 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1415 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1197_0567 :
    rowColumnCheck integerGrams directData pair1197 567 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0567
      21 21 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0567
        1197 567 0 0 21 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 9 21
        10 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1416 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_0625 :
    rowColumnCheck integerGrams directData pair1197 625 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0625
      21 21 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0625
        1197 625 0 0 21 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 10 21
        138 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1417 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_0682 :
    rowColumnCheck integerGrams directData pair1197 682 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0682
      21 21 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0682
        1197 682 0 0 21 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 11 21
        130 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1418 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
