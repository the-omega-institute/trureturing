/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/Columns16
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2075_0521 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/Columns16.coefficient_2075_0521
   digest: Exact coefficient_2075_0521 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2075_0521 :
    rowColumnCheck integerGrams directData pair2075 521 = true := by
  apply row_decoded_column integerGrams directData pair2075 pair0521
    521 pair_query0521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair0521
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2075 pair0521
      47 54 8 21 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2075.permutations pair_query0521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2075 pair0521
        2075 521 2 1 8 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2075 pair_query0521
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 8 21 54
        85 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3157 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 21 8 54
        87 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3170 ordered_query0590
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 8 21 47
        87 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3626 ordered_query1454
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 8 47
        85 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3639 ordered_query0583
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2075_0748 :
    rowColumnCheck integerGrams directData pair2075 748 = true := by
  apply row_decoded_column integerGrams directData pair2075 pair0748
    748 pair_query0748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair0748
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2075 pair0748
      47 54 12 22 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2075.permutations pair_query0748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2075 pair0748
        2075 748 2 1 8 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2075 pair_query0748
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 22 54
        81 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 22 12 54
        83 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3171 ordered_query0858
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 12 22 47
        83 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3630 ordered_query1521
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 12 47
        81 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3640 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2075_1295 :
    rowColumnCheck integerGrams directData pair2075 1295 = true := by
  apply row_decoded_column integerGrams directData pair2075 pair1295
    1295 pair_query1295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1295
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2075 pair1295
      47 54 23 30 0
      0 0 0 0
      pair_query2075.permutations pair_query1295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2075 pair1295
        2075 1295 2 1 8 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1295
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 30 54
        51 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3172 ordered_query2064
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 23 54
        49 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3179 ordered_query1595
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 23 30 47
        49 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3641 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 30 23 47
        51 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3648 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2075_1339 :
    rowColumnCheck integerGrams directData pair2075 1339 = true := by
  apply row_decoded_column integerGrams directData pair2075 pair1339
    1339 pair_query1339.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1339
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2075 pair1339
      47 54 24 31 0
      0 0 0 0
      pair_query2075.permutations pair_query1339.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2075 pair1339
        2075 1339 2 1 8 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1339
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 24 31 54
        59 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3173 ordered_query2131
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 31 24 54
        57 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3180 ordered_query1662
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 24 31 47
        57 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3642 ordered_query2124
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 31 24 47
        59 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3649 ordered_query1655
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2075_1382 :
    rowColumnCheck integerGrams directData pair2075 1382 = true := by
  apply row_decoded_column integerGrams directData pair2075 pair1382
    1382 pair_query1382.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1382
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2075 pair1382
      47 54 25 32 0
      0 0 0 0
      pair_query2075.permutations pair_query1382.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2075 pair1382
        2075 1382 2 1 8 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1382
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 32 54
        187 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3174 ordered_query2198
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 32 25 54
        185 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3181 ordered_query1729
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 25 32 47
        185 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3643 ordered_query2191
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 32 25 47
        187 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3650 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2075_1424 :
    rowColumnCheck integerGrams directData pair2075 1424 = true := by
  apply row_decoded_column integerGrams directData pair2075 pair1424
    1424 pair_query1424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1424
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2075 pair1424
      47 54 26 33 0
      0 0 0 0
      pair_query2075.permutations pair_query1424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2075 pair1424
        2075 1424 2 1 8 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1424
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 33 54
        179 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3175 ordered_query2265
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 33 26 54
        177 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3182 ordered_query1796
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 26 33 47
        177 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3644 ordered_query2258
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 33 26 47
        179 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3651 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2075_1465 :
    rowColumnCheck integerGrams directData pair2075 1465 = true := by
  apply row_decoded_column integerGrams directData pair2075 pair1465
    1465 pair_query1465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1465
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2075 pair1465
      47 54 27 34 0
      0 0 0 0
      pair_query2075.permutations pair_query1465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2075 pair1465
        2075 1465 2 1 8 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1465
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 34 54
        55 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3176 ordered_query2332
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 34 27 54
        53 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3183 ordered_query1863
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 27 34 47
        53 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3645 ordered_query2325
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 34 27 47
        55 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3652 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2075_1505 :
    rowColumnCheck integerGrams directData pair2075 1505 = true := by
  apply row_decoded_column integerGrams directData pair2075 pair1505
    1505 pair_query1505.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1505
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2075 pair1505
      47 54 28 35 0
      0 0 0 0
      pair_query2075.permutations pair_query1505.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2075 pair1505
        2075 1505 2 1 8 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1505
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 28 35 54
        119 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3177 ordered_query2399
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 35 28 54
        117 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3184 ordered_query1930
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 28 35 47
        117 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3646 ordered_query2392
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 35 28 47
        119 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3653 ordered_query1923
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2075_1544 :
    rowColumnCheck integerGrams directData pair2075 1544 = true := by
  apply row_decoded_column integerGrams directData pair2075 pair1544
    1544 pair_query1544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1544
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2075 pair1544
      47 54 29 36 0
      0 0 0 0
      pair_query2075.permutations pair_query1544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2075 pair1544
        2075 1544 2 1 8 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1544
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 29 36 54
        115 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3178 ordered_query2466
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 36 29 54
        113 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3185 ordered_query1997
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 29 36 47
        113 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3647 ordered_query2459
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 36 29 47
        115 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3654 ordered_query1990
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2075_1820 :
    rowColumnCheck integerGrams directData pair2075 1820 = true := by
  apply row_decoded_column integerGrams directData pair2075 pair1820
    1820 pair_query1820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair1820
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2075 pair1820
      47 54 37 44 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2075.permutations pair_query1820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2075 pair1820
        2075 1820 2 1 8 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2075 pair_query1820
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 44 54
        16 1 20 37 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3186 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0837 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 37 54
        18 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3193 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 44 47
        18 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3655 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 37 47
        16 1 27 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3662 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1110 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2075_2026 :
    rowColumnCheck integerGrams directData pair2075 2026 = true := by
  apply row_decoded_column integerGrams directData pair2075 pair2026
    2026 pair_query2026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair2026
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2075 pair2026
      47 54 45 46 0
      0 0 0 0
      pair_query2075.permutations pair_query2026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2075 pair2026
        2075 2026 2 1 8 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2075 pair_query2026
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 46 54
        50 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3194 ordered_query3136
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 45 54
        48 2 20 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query3069
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 45 46 47
        48 2 23 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3663 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 46 45 47
        50 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3664 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2075_2075 :
    rowColumnCheck integerGrams directData pair2075 2075 = true := by
  apply row_decoded_column integerGrams directData pair2075 pair2075
    2075 pair_query2075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2075 pair2075
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2075 pair2075
      47 54 47 54 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query2075.permutations pair_query2075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2075 pair2075
        2075 2075 2 1 8 8 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query2075 pair_query2075
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 54 54
        0 0 47 54 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 47 54
        2 1 8 8 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 54 47
        2 1 18 18 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3665 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 47 47
        0 0 54 47 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3672 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3665 (by decide +kernel))
  · exact scalar057_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
