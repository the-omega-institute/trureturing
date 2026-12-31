/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch003.coefficient_1289_2224
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1289_2224 :
    rowColumnCheck integerGrams directData pair1289 2224 = true := by
  apply row_decoded_column integerGrams directData pair1289 pair2224
    2224 pair_query2224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1289 pair2224
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1289 pair2224
      23 24 57 58 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1289.permutations pair_query2224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1289 pair2224
        1289 2224 8 1 5 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1289 pair_query2224
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 58 24
        50 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query3910
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 57 24
        58 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query3843
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 57 58 23
        58 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1665 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 58 57 23
        50 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1666 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1289_2243 :
    rowColumnCheck integerGrams directData pair1289 2243 = true := by
  apply row_decoded_column integerGrams directData pair1289 pair2243
    2243 pair_query2243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1289 pair2243
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1289 pair2243
      23 24 59 60 0
      0 0 0 0
      pair_query1289.permutations pair_query2243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1289 pair2243
        1289 2243 8 1 5 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1289 pair_query2243
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 60 24
        186 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query4044
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 59 24
        178 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query3977
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 59 60 23
        178 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1667 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 60 59 23
        186 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1668 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1290_0002 :
    rowColumnCheck integerGrams directData pair1290 2 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair0002
    2 pair_query0002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair0002
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair0002
      23 25 0 2 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query1290.permutations pair_query0002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair0002
        1290 2 136 1 5 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query0002
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 2 25
        34 1 10 2 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query1541 ordered_query0159
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 0 25
        170 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1543 ordered_query0025
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 0 2 23
        170 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1675 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 2 0 23
        34 1 12 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query1677 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0480 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_1290_0069 :
    rowColumnCheck integerGrams directData pair1290 69 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair0069
    69 pair_query0069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair0069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair0069
      23 25 1 3 0
      0 0 0 0
      pair_query1290.permutations pair_query0069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair0069
        1290 69 136 1 5 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query0069
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 3 25
        42 2 10 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query0226
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 1 25
        162 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1544 ordered_query0092
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 1 3 23
        162 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1676 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 3 1 23
        42 2 18 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1678 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1290_0264 :
    rowColumnCheck integerGrams directData pair1290 264 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair0264
    264 pair_query0264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair0264
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair0264
      23 25 4 6 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1290.permutations pair_query0264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair0264
        1290 264 136 1 5 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query0264
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 6 25
        38 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query0427
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 6 4 25
        174 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1547 ordered_query0293
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 4 6 23
        174 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1679 ordered_query0425
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 6 4 23
        38 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1681 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1290_0327 :
    rowColumnCheck integerGrams directData pair1290 327 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair0327
    327 pair_query0327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair0327
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair0327
      23 25 5 7 0
      0 0 0 0
      pair_query1290.permutations pair_query0327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair0327
        1290 327 136 1 5 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query0327
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 5 7 25
        46 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1546 ordered_query0494
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 7 5 25
        166 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1548 ordered_query0360
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 5 7 23
        166 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1680 ordered_query0492
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 7 5 23
        46 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1682 ordered_query0358
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1290_0510 :
    rowColumnCheck integerGrams directData pair1290 510 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair0510
    510 pair_query0510.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair0510
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair0510
      23 25 8 10 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1290.permutations pair_query0510.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair0510
        1290 510 136 1 5 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query0510
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 10 25
        102 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query0695
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 10 8 25
        238 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1551 ordered_query0561
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 8 10 23
        238 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1683 ordered_query0693
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 10 8 23
        102 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1685 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1290_0569 :
    rowColumnCheck integerGrams directData pair1290 569 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair0569
    569 pair_query0569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair0569
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair0569
      23 25 9 11 0
      0 0 0 0
      pair_query1290.permutations pair_query0569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair0569
        1290 569 136 1 5 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query0569
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 9 11 25
        110 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1550 ordered_query0762
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 11 9 25
        230 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1552 ordered_query0628
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 9 11 23
        230 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1684 ordered_query0760
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 11 9 23
        110 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1686 ordered_query0626
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1290_0740 :
    rowColumnCheck integerGrams directData pair1290 740 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair0740
    740 pair_query0740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair0740
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair0740
      23 25 12 14 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1290.permutations pair_query0740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair0740
        1290 740 136 1 5 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query0740
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 14 25
        98 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query0963
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 14 12 25
        234 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1555 ordered_query0829
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 12 14 23
        234 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1687 ordered_query0961
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 14 12 23
        98 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1689 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1290_0795 :
    rowColumnCheck integerGrams directData pair1290 795 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair0795
    795 pair_query0795.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair0795
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair0795
      23 25 13 15 0
      0 0 0 0
      pair_query1290.permutations pair_query0795.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair0795
        1290 795 136 1 5 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query0795
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 13 15 25
        106 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1554 ordered_query1030
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 15 13 25
        226 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1556 ordered_query0896
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 13 15 23
        226 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1688 ordered_query1028
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 15 13 23
        106 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1690 ordered_query0894
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1290_0954 :
    rowColumnCheck integerGrams directData pair1290 954 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair0954
    954 pair_query0954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair0954
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair0954
      23 25 16 18 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1290.permutations pair_query0954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair0954
        1290 954 136 1 5 4 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query0954
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 18 25
        32 1 20 32 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0832 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 16 25
        168 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1559 ordered_query1097
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 16 18 23
        168 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1691 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 16 23
        32 1 22 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1693 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0910 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1290_1005 :
    rowColumnCheck integerGrams directData pair1290 1005 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair1005
    1005 pair_query1005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair1005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair1005
      23 25 17 19 0
      0 0 0 0
      pair_query1290.permutations pair_query1005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair1005
        1290 1005 136 1 5 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query1005
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 19 25
        40 2 20 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query1298
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 17 25
        160 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1560 ordered_query1164
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 17 19 23
        160 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1692 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 19 17 23
        40 2 22 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1694 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1290_1290 :
    rowColumnCheck integerGrams directData pair1290 1290 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair1290
    1290 pair_query1290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair1290
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair1290
      23 25 23 25 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1290.permutations pair_query1290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair1290
        1290 1290 136 1 5 5 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query1290
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 25 25
        0 0 23 25 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 23 25
        136 1 5 5 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 25 23
        136 1 15 15 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query1698 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 23 23
        0 0 25 23 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1700 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1698 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1290_1334 :
    rowColumnCheck integerGrams directData pair1290 1334 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair1334
    1334 pair_query1334.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair1334
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair1334
      23 25 24 26 0
      0 0 0 0
      pair_query1290.permutations pair_query1334.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair1334
        1290 1334 136 1 5 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query1334
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 26 25
        8 1 5 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 24 25
        128 1 5 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 26 23
        128 1 25 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 24 23
        8 1 25 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1701 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1015 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1290_1577 :
    rowColumnCheck integerGrams directData pair1290 1577 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair1577
    1577 pair_query1577.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair1577
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair1577
      23 25 30 32 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1290.permutations pair_query1577.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair1577
        1290 1577 136 1 5 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query1577
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 32 25
        2 1 20 32 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1571 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0832 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 30 25
        138 2 20 24 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1573 ordered_query2035
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 30 32 23
        138 2 21 25 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1705 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 30 23
        2 1 22 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1707 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0910 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1290_1614 :
    rowColumnCheck integerGrams directData pair1290 1614 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair1614
    1614 pair_query1614.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair1614
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair1614
      23 25 31 33 0
      0 0 0 0
      pair_query1290.permutations pair_query1614.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair1614
        1290 1614 136 1 5 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query1614
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 33 25
        10 2 20 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query2236
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 31 25
        130 2 20 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query2102
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 31 33 23
        130 2 22 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1706 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 33 31 23
        10 2 22 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1708 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1290_1815 :
    rowColumnCheck integerGrams directData pair1290 1815 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair1815
    1815 pair_query1815.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair1815
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair1815
      23 25 37 39 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1290.permutations pair_query1815.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair1815
        1290 1815 136 1 5 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query1815
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 39 25
        35 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query2638
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 39 37 25
        171 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1580 ordered_query2504
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 37 39 23
        171 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1712 ordered_query2636
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 39 37 23
        35 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1714 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1290_1845 :
    rowColumnCheck integerGrams directData pair1290 1845 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair1845
    1845 pair_query1845.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair1845
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair1845
      23 25 38 40 0
      0 0 0 0
      pair_query1290.permutations pair_query1845.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair1845
        1290 1845 136 1 5 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query1845
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 38 40 25
        43 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1579 ordered_query2705
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 40 38 25
        163 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1581 ordered_query2571
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 38 40 23
        163 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1713 ordered_query2703
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 40 38 23
        43 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1715 ordered_query2569
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1290_2070 :
    rowColumnCheck integerGrams directData pair1290 2070 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair2070
    2070 pair_query2070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair2070
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair2070
      23 25 47 49 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1290.permutations pair_query2070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair2070
        1290 2070 136 1 5 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query2070
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 49 25
        51 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query3308
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 47 25
        187 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1590 ordered_query3174
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 47 49 23
        187 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1722 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 49 47 23
        51 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1724 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1290_2090 :
    rowColumnCheck integerGrams directData pair1290 2090 = true := by
  apply row_decoded_column integerGrams directData pair1290 pair2090
    2090 pair_query2090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1290 pair2090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1290 pair2090
      23 25 48 50 0
      0 0 0 0
      pair_query1290.permutations pair_query2090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1290 pair2090
        1290 2090 136 1 5 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1290 pair_query2090
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 48 50 25
        59 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1589 ordered_query3375
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 50 48 25
        179 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1591 ordered_query3241
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 48 50 23
        179 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1723 ordered_query3373
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 50 48 23
        59 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1725 ordered_query3239
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
