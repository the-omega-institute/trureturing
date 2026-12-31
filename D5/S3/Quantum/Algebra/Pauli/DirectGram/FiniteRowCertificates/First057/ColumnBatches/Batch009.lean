/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch009.coefficient_2231_0023
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2231_0023 :
    rowColumnCheck integerGrams directData pair2231 23 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair0023
    23 pair_query0023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0023
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair0023
      57 65 0 23 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query2231.permutations pair_query0023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair0023
        2231 23 34 1 9 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0023
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 23 65
        16 1 10 8 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query3819 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 0 65
        50 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3842 ordered_query0065
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 0 23 57
        50 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query4355 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 0 57
        16 1 18 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query4378 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0720 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_2231_0090 :
    rowColumnCheck integerGrams directData pair2231 90 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair0090
    90 pair_query0090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0090
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair0090
      57 65 1 24 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2231.permutations pair_query0090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair0090
        2231 90 34 1 9 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0090
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 24 65
        24 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3820 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 24 1 65
        58 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3843 ordered_query0132
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 1 24 57
        58 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4356 ordered_query1665
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 1 57
        24 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4379 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2231_0156 :
    rowColumnCheck integerGrams directData pair2231 156 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair0156
    156 pair_query0156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0156
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair0156
      57 65 2 25 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2231.permutations pair_query0156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair0156
        2231 156 34 1 9 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0156
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 25 65
        152 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query1740
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 25 2 65
        186 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3844 ordered_query0199
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 2 25 57
        186 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4357 ordered_query1732
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 25 2 57
        152 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4380 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2231_0221 :
    rowColumnCheck integerGrams directData pair2231 221 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair0221
    221 pair_query0221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0221
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair0221
      57 65 3 26 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2231.permutations pair_query0221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair0221
        2231 221 34 1 9 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0221
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 26 65
        144 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3822 ordered_query1807
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 3 65
        178 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3845 ordered_query0266
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 3 26 57
        178 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4358 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 26 3 57
        144 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4381 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2231_0285 :
    rowColumnCheck integerGrams directData pair2231 285 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair0285
    285 pair_query0285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0285
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair0285
      57 65 4 27 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2231.permutations pair_query0285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair0285
        2231 285 34 1 9 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0285
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 27 65
        20 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3823 ordered_query1874
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 27 4 65
        54 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3846 ordered_query0333
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 4 27 57
        54 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4359 ordered_query1866
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 27 4 57
        20 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4382 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2231_0528 :
    rowColumnCheck integerGrams directData pair2231 528 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair0528
    528 pair_query0528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0528
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair0528
      57 65 8 28 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2231.permutations pair_query0528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair0528
        2231 528 34 1 9 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0528
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 28 65
        84 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3827 ordered_query1941
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 28 8 65
        118 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3847 ordered_query0601
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 8 28 57
        118 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4363 ordered_query1933
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 28 8 57
        84 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4383 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2231_0755 :
    rowColumnCheck integerGrams directData pair2231 755 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair0755
    755 pair_query0755.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0755
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair0755
      57 65 12 29 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2231.permutations pair_query0755.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair0755
        2231 755 34 1 9 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0755
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 29 65
        80 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3831 ordered_query2008
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 29 12 65
        114 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3848 ordered_query0869
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 12 29 57
        114 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4367 ordered_query2000
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 29 12 57
        80 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4384 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2231_0966 :
    rowColumnCheck integerGrams directData pair2231 966 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair0966
    966 pair_query0966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0966
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair0966
      57 65 16 30 0
      0 0 0 0
      pair_query2231.permutations pair_query0966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair0966
        2231 966 34 1 9 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0966
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 30 65
        18 2 10 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 16 65
        48 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query1137
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 16 30 57
        48 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4371 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 16 57
        18 2 18 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4385 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2231_1017 :
    rowColumnCheck integerGrams directData pair2231 1017 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair1017
    1017 pair_query1017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1017
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair1017
      57 65 17 31 0
      0 0 0 0
      pair_query2231.permutations pair_query1017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair1017
        2231 1017 34 1 9 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1017
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 17 31 65
        26 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3836 ordered_query2142
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 31 17 65
        56 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3850 ordered_query1204
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 17 31 57
        56 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4372 ordered_query2134
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 31 17 57
        26 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4386 ordered_query1196
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2231_1067 :
    rowColumnCheck integerGrams directData pair2231 1067 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair1067
    1067 pair_query1067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair1067
      57 65 18 32 0
      0 0 0 0
      pair_query2231.permutations pair_query1067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair1067
        2231 1067 34 1 9 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1067
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 18 32 65
        154 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3837 ordered_query2209
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 32 18 65
        184 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3851 ordered_query1271
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 18 32 57
        184 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4373 ordered_query2201
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 32 18 57
        154 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4387 ordered_query1263
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2231_1116 :
    rowColumnCheck integerGrams directData pair2231 1116 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair1116
    1116 pair_query1116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1116
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair1116
      57 65 19 33 0
      0 0 0 0
      pair_query2231.permutations pair_query1116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair1116
        2231 1116 34 1 9 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1116
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 19 33 65
        146 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3838 ordered_query2276
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 33 19 65
        176 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3852 ordered_query1338
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 19 33 57
        176 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4374 ordered_query2268
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 33 19 57
        146 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4388 ordered_query1330
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2231_1164 :
    rowColumnCheck integerGrams directData pair2231 1164 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair1164
    1164 pair_query1164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1164
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair1164
      57 65 20 34 0
      0 0 0 0
      pair_query2231.permutations pair_query1164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair1164
        2231 1164 34 1 9 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1164
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 20 34 65
        22 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3839 ordered_query2343
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 34 20 65
        52 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3853 ordered_query1405
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 20 34 57
        52 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4375 ordered_query2335
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 34 20 57
        22 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4389 ordered_query1397
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2231_1211 :
    rowColumnCheck integerGrams directData pair2231 1211 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair1211
    1211 pair_query1211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1211
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair1211
      57 65 21 35 0
      0 0 0 0
      pair_query2231.permutations pair_query1211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair1211
        2231 1211 34 1 9 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1211
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 21 35 65
        86 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3840 ordered_query2410
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 35 21 65
        116 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3854 ordered_query1472
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 21 35 57
        116 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4376 ordered_query2402
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 35 21 57
        86 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4390 ordered_query1464
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2231_1257 :
    rowColumnCheck integerGrams directData pair2231 1257 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair1257
    1257 pair_query1257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1257
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair1257
      57 65 22 36 0
      0 0 0 0
      pair_query2231.permutations pair_query1257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair1257
        2231 1257 34 1 9 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1257
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 22 36 65
        82 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3841 ordered_query2477
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 36 22 65
        112 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3855 ordered_query1539
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 22 36 57
        112 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4377 ordered_query2469
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 36 22 57
        82 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4391 ordered_query1531
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2231_1821 :
    rowColumnCheck integerGrams directData pair2231 1821 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair1821
    1821 pair_query1821.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1821
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair1821
      57 65 37 45 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2231.permutations pair_query1821.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair1821
        2231 1821 34 1 9 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1821
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 45 65
        17 1 30 28 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3856 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 45 37 65
        51 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3864 ordered_query2544
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 37 45 57
        51 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4392 ordered_query3072
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 37 57
        17 1 38 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4400 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1540 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2231_2004 :
    rowColumnCheck integerGrams directData pair2231 2004 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair2004
    2004 pair_query2004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair2004
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair2004
      57 65 44 46 0
      0 0 0 0
      pair_query2231.permutations pair_query2004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair2004
        2231 2004 34 1 9 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query2004
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 46 65
        19 2 24 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 46 44 65
        49 2 24 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3865 ordered_query3013
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 44 46 57
        49 2 26 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4399 ordered_query3139
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 44 57
        19 2 26 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4401 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2231_2076 :
    rowColumnCheck integerGrams directData pair2231 2076 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair2076
    2076 pair_query2076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair2076
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair2076
      57 65 47 55 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2231.permutations pair_query2076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair2076
        2231 2076 34 1 9 8 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query2076
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 55 65
        1 1 30 28 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3866 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 55 47 65
        35 2 24 20 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3874 ordered_query3214
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 47 55 57
        35 2 25 21 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4402 ordered_query3742
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 47 57
        1 1 38 20 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4410 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1540 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2231_2189 :
    rowColumnCheck integerGrams directData pair2231 2189 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair2189
    2189 pair_query2189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair2189
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair2189
      57 65 54 56 0
      0 0 0 0
      pair_query2231.permutations pair_query2189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair2189
        2231 2189 34 1 9 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query2189
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 56 65
        3 2 24 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 56 54 65
        33 2 24 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3875 ordered_query3683
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 54 56 57
        33 2 26 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4409 ordered_query3809
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 54 57
        3 2 26 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2231_2231 :
    rowColumnCheck integerGrams directData pair2231 2231 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair2231
    2231 pair_query2231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair2231
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair2231
      57 65 57 65 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query2231.permutations pair_query2231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair2231
        2231 2231 34 1 9 9 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query2231
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 65 65
        0 0 57 65 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3884 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 57 65
        34 1 9 9 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 65 57
        34 1 19 19 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query4412 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 57 57
        0 0 65 57 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query4420 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4412 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_2231_2274 :
    rowColumnCheck integerGrams directData pair2231 2274 = true := by
  apply row_decoded_column integerGrams directData pair2231 pair2274
    2274 pair_query2274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair2274
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2231 pair2274
      57 65 64 66 0
      0 0 0 0
      pair_query2231.permutations pair_query2274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2231 pair2274
        2231 2274 34 1 9 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2231 pair_query2274
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 66 65
        2 1 9 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 64 65
        32 1 9 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 66 57
        32 1 29 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 64 57
        2 1 29 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1179 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2232_0030 :
    rowColumnCheck integerGrams directData pair2232 30 = true := by
  apply row_decoded_column integerGrams directData pair2232 pair0030
    30 pair_query0030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair0030
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2232 pair0030
      57 66 0 30 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query2232.permutations pair_query0030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2232 pair0030
        2232 30 32 1 9 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query2232 pair_query0030
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 30 66
        16 1 10 9 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query3819 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 0 66
        48 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3849 ordered_query0066
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 0 30 57
        48 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query4422 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 0 57
        16 1 19 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query4452 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0760 (by decide +kernel))
  · exact scalar057_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
