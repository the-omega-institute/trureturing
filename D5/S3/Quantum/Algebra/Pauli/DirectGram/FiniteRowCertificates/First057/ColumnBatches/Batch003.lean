/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch003.coefficient_2225_0002
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2225_0002 :
    rowColumnCheck integerGrams directData pair2225 2 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair0002
    2 pair_query0002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair0002
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair0002
      57 59 0 2 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query2225.permutations pair_query0002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair0002
        2225 2 136 1 9 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query0002
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 2 59
        16 1 10 2 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query3819 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 0 59
        152 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3821 ordered_query0059
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 0 2 57
        152 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3953 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 0 57
        16 1 12 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query3955 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0480 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_2225_0069 :
    rowColumnCheck integerGrams directData pair2225 69 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair0069
    69 pair_query0069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair0069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair0069
      57 59 1 3 0
      0 0 0 0
      pair_query2225.permutations pair_query0069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair0069
        2225 69 136 1 9 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query0069
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 3 59
        24 2 10 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3820 ordered_query0260
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 1 59
        144 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3822 ordered_query0126
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 1 3 57
        144 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3954 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 3 1 57
        24 2 18 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3956 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2225_0264 :
    rowColumnCheck integerGrams directData pair2225 264 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair0264
    264 pair_query0264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair0264
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair0264
      57 59 4 6 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2225.permutations pair_query0264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair0264
        2225 264 136 1 9 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query0264
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 6 59
        20 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3823 ordered_query0461
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 6 4 59
        156 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3825 ordered_query0327
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 4 6 57
        156 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3957 ordered_query0459
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 6 4 57
        20 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3959 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2225_0327 :
    rowColumnCheck integerGrams directData pair2225 327 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair0327
    327 pair_query0327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair0327
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair0327
      57 59 5 7 0
      0 0 0 0
      pair_query2225.permutations pair_query0327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair0327
        2225 327 136 1 9 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query0327
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 5 7 59
        28 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3824 ordered_query0528
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 7 5 59
        148 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3826 ordered_query0394
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 5 7 57
        148 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3958 ordered_query0526
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 7 5 57
        28 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3960 ordered_query0392
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2225_0510 :
    rowColumnCheck integerGrams directData pair2225 510 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair0510
    510 pair_query0510.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair0510
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair0510
      57 59 8 10 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2225.permutations pair_query0510.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair0510
        2225 510 136 1 9 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query0510
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 10 59
        84 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3827 ordered_query0729
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 10 8 59
        220 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3829 ordered_query0595
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 8 10 57
        220 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3961 ordered_query0727
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 10 8 57
        84 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3963 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2225_0569 :
    rowColumnCheck integerGrams directData pair2225 569 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair0569
    569 pair_query0569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair0569
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair0569
      57 59 9 11 0
      0 0 0 0
      pair_query2225.permutations pair_query0569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair0569
        2225 569 136 1 9 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query0569
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 9 11 59
        92 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3828 ordered_query0796
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 11 9 59
        212 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3830 ordered_query0662
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 9 11 57
        212 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3962 ordered_query0794
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 11 9 57
        92 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3964 ordered_query0660
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2225_0740 :
    rowColumnCheck integerGrams directData pair2225 740 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair0740
    740 pair_query0740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair0740
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair0740
      57 59 12 14 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2225.permutations pair_query0740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair0740
        2225 740 136 1 9 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query0740
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 14 59
        80 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3831 ordered_query0997
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 14 12 59
        216 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3833 ordered_query0863
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 12 14 57
        216 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3965 ordered_query0995
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 14 12 57
        80 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3967 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2225_0795 :
    rowColumnCheck integerGrams directData pair2225 795 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair0795
    795 pair_query0795.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair0795
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair0795
      57 59 13 15 0
      0 0 0 0
      pair_query2225.permutations pair_query0795.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair0795
        2225 795 136 1 9 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query0795
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 13 15 59
        88 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3832 ordered_query1064
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 15 13 59
        208 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3834 ordered_query0930
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 13 15 57
        208 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3966 ordered_query1062
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 15 13 57
        88 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3968 ordered_query0928
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2225_0954 :
    rowColumnCheck integerGrams directData pair2225 954 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair0954
    954 pair_query0954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair0954
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair0954
      57 59 16 18 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2225.permutations pair_query0954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair0954
        2225 954 136 1 9 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query0954
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 18 59
        18 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 18 16 59
        154 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3837 ordered_query1131
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 16 18 57
        154 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3969 ordered_query1263
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 16 57
        18 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3971 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2225_1005 :
    rowColumnCheck integerGrams directData pair2225 1005 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair1005
    1005 pair_query1005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair1005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair1005
      57 59 17 19 0
      0 0 0 0
      pair_query2225.permutations pair_query1005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair1005
        2225 1005 136 1 9 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query1005
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 17 19 59
        26 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3836 ordered_query1332
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 19 17 59
        146 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3838 ordered_query1198
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 17 19 57
        146 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3970 ordered_query1330
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 19 17 57
        26 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3972 ordered_query1196
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2225_1290 :
    rowColumnCheck integerGrams directData pair2225 1290 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair1290
    1290 pair_query1290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair1290
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair1290
      57 59 23 25 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2225.permutations pair_query1290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair1290
        2225 1290 136 1 9 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query1290
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 25 59
        50 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query1734
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 25 23 59
        186 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3844 ordered_query1600
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 23 25 57
        186 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3976 ordered_query1732
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 25 23 57
        50 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3978 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2225_1334 :
    rowColumnCheck integerGrams directData pair2225 1334 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair1334
    1334 pair_query1334.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair1334
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair1334
      57 59 24 26 0
      0 0 0 0
      pair_query2225.permutations pair_query1334.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair1334
        2225 1334 136 1 9 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query1334
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 24 26 59
        58 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3843 ordered_query1801
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 24 59
        178 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3845 ordered_query1667
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 24 26 57
        178 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3977 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 26 24 57
        58 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3979 ordered_query1665
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2225_1577 :
    rowColumnCheck integerGrams directData pair2225 1577 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair1577
    1577 pair_query1577.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair1577
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair1577
      57 59 30 32 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2225.permutations pair_query1577.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair1577
        2225 1577 136 1 9 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query1577
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 32 59
        48 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query2203
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 32 30 59
        184 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3851 ordered_query2069
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 30 32 57
        184 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3983 ordered_query2201
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 32 30 57
        48 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3985 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2225_1614 :
    rowColumnCheck integerGrams directData pair2225 1614 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair1614
    1614 pair_query1614.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair1614
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair1614
      57 59 31 33 0
      0 0 0 0
      pair_query2225.permutations pair_query1614.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair1614
        2225 1614 136 1 9 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query1614
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 31 33 59
        56 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3850 ordered_query2270
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 33 31 59
        176 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3852 ordered_query2136
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 31 33 57
        176 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3984 ordered_query2268
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 33 31 57
        56 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3986 ordered_query2134
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2225_1815 :
    rowColumnCheck integerGrams directData pair2225 1815 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair1815
    1815 pair_query1815.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair1815
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair1815
      57 59 37 39 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2225.permutations pair_query1815.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair1815
        2225 1815 136 1 9 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query1815
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 39 59
        17 1 30 22 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3856 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 37 59
        153 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3858 ordered_query2538
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 37 39 57
        153 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3990 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 37 57
        17 1 32 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3992 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1300 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2225_1845 :
    rowColumnCheck integerGrams directData pair2225 1845 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair1845
    1845 pair_query1845.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair1845
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair1845
      57 59 38 40 0
      0 0 0 0
      pair_query2225.permutations pair_query1845.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair1845
        2225 1845 136 1 9 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query1845
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 38 40 59
        25 2 24 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3857 ordered_query2739
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 40 38 59
        145 2 24 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3859 ordered_query2605
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 38 40 57
        145 2 26 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3991 ordered_query2737
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 40 38 57
        25 2 26 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3993 ordered_query2603
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2225_2070 :
    rowColumnCheck integerGrams directData pair2225 2070 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair2070
    2070 pair_query2070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair2070
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair2070
      57 59 47 49 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2225.permutations pair_query2070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair2070
        2225 2070 136 1 9 8 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query2070
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 49 59
        1 1 30 22 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3866 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 47 59
        137 2 24 20 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3868 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 49 57
        137 2 25 21 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4000 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 47 57
        1 1 32 20 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4002 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1300 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2225_2090 :
    rowColumnCheck integerGrams directData pair2225 2090 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair2090
    2090 pair_query2090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair2090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair2090
      57 59 48 50 0
      0 0 0 0
      pair_query2225.permutations pair_query2090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair2090
        2225 2090 136 1 9 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query2090
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 48 50 59
        9 2 24 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3867 ordered_query3409
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 50 48 59
        129 2 24 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3869 ordered_query3275
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 48 50 57
        129 2 26 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4001 ordered_query3407
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 50 48 57
        9 2 26 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4003 ordered_query3273
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2225_2225 :
    rowColumnCheck integerGrams directData pair2225 2225 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair2225
    2225 pair_query2225.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair2225
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair2225
      57 59 57 59 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query2225.permutations pair_query2225.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair2225
        2225 2225 136 1 9 9 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query2225
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 59 59
        0 0 57 59 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3878 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 57 59
        136 1 9 9 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 59 57
        136 1 19 19 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query4010 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 57 57
        0 0 59 57 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query4012 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4010 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_2225_2235 :
    rowColumnCheck integerGrams directData pair2225 2235 = true := by
  apply row_decoded_column integerGrams directData pair2225 pair2235
    2235 pair_query2235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2225 pair2235
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2225 pair2235
      57 59 58 60 0
      0 0 0 0
      pair_query2225.permutations pair_query2235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2225 pair2235
        2225 2235 136 1 9 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2225 pair_query2235
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 60 59
        8 1 9 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 58 59
        128 1 9 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 60 57
        128 1 29 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 58 57
        8 1 29 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4013 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1179 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
