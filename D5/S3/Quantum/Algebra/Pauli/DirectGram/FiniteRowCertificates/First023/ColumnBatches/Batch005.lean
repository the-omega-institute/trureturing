/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First023/ColumnBatches/Batch005.coefficient_1291_2226
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1291_2226 :
    rowColumnCheck integerGrams directData pair1291 2226 = true := by
  apply row_decoded_column integerGrams directData pair1291 pair2226
    2226 pair_query2226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1291 pair2226
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1291 pair2226
      23 26 57 60 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1291.permutations pair_query2226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1291 pair2226
        1291 2226 128 1 5 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1291 pair_query2226
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 57 60 26
        50 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1598 ordered_query4046
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 60 57 26
        178 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1601 ordered_query3845
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 57 60 23
        178 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1799 ordered_query4043
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 60 57 23
        50 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1802 ordered_query3842
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1291_2234 :
    rowColumnCheck integerGrams directData pair1291 2234 = true := by
  apply row_decoded_column integerGrams directData pair1291 pair2234
    2234 pair_query2234.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1291 pair2234
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1291 pair2234
      23 26 58 59 0
      0 0 0 0
      pair_query1291.permutations pair_query2234.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1291 pair2234
        1291 2234 128 1 5 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1291 pair_query2234
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 58 59 26
        58 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1599 ordered_query3979
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 58 26
        186 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1600 ordered_query3912
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 58 59 23
        186 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1800 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 59 58 23
        58 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1801 ordered_query3909
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1292_0004 :
    rowColumnCheck integerGrams directData pair1292 4 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair0004
    4 pair_query0004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair0004
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair0004
      23 27 0 4 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query1292.permutations pair_query0004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair0004
        1292 4 4 1 5 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query0004
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 4 27
        34 1 10 4 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query1541 ordered_query0295
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 0 27
        38 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1545 ordered_query0027
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 0 4 23
        38 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1809 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 4 0 23
        34 1 14 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query1813 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0560 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_1292_0071 :
    rowColumnCheck integerGrams directData pair1292 71 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair0071
    71 pair_query0071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair0071
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair0071
      23 27 1 5 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1292.permutations pair_query0071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair0071
        1292 71 4 1 5 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query0071
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 5 27
        42 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query0362
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 5 1 27
        46 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1546 ordered_query0094
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 1 5 23
        46 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1810 ordered_query0358
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 5 1 23
        42 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1814 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1292_0137 :
    rowColumnCheck integerGrams directData pair1292 137 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair0137
    137 pair_query0137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair0137
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair0137
      23 27 2 6 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1292.permutations pair_query0137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair0137
        1292 137 4 1 5 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query0137
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 6 27
        170 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query0429
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 6 2 27
        174 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1547 ordered_query0161
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 2 6 23
        174 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1811 ordered_query0425
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 6 2 23
        170 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1815 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1292_0202 :
    rowColumnCheck integerGrams directData pair1292 202 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair0202
    202 pair_query0202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair0202
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair0202
      23 27 3 7 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1292.permutations pair_query0202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair0202
        1292 202 4 1 5 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query0202
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 7 27
        162 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1544 ordered_query0496
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 7 3 27
        166 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1548 ordered_query0228
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 3 7 23
        166 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1812 ordered_query0492
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 7 3 23
        162 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1816 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1292_0512 :
    rowColumnCheck integerGrams directData pair1292 512 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair0512
    512 pair_query0512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair0512
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair0512
      23 27 8 12 0
      0 0 0 0
      pair_query1292.permutations pair_query0512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair0512
        1292 512 4 1 5 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query0512
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 12 27
        102 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query0831
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 8 27
        98 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query0563
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 8 12 23
        98 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1817 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 12 8 23
        102 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1821 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1292_0571 :
    rowColumnCheck integerGrams directData pair1292 571 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair0571
    571 pair_query0571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair0571
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair0571
      23 27 9 13 0
      0 0 0 0
      pair_query1292.permutations pair_query0571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair0571
        1292 571 4 1 5 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query0571
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 9 13 27
        110 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1550 ordered_query0898
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 13 9 27
        106 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1554 ordered_query0630
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 9 13 23
        106 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1818 ordered_query0894
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 13 9 23
        110 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1822 ordered_query0626
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1292_0629 :
    rowColumnCheck integerGrams directData pair1292 629 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair0629
    629 pair_query0629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair0629
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair0629
      23 27 10 14 0
      0 0 0 0
      pair_query1292.permutations pair_query0629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair0629
        1292 629 4 1 5 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query0629
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 10 14 27
        238 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1551 ordered_query0965
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 14 10 27
        234 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1555 ordered_query0697
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 10 14 23
        234 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1819 ordered_query0961
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 14 10 23
        238 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1823 ordered_query0693
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1292_0686 :
    rowColumnCheck integerGrams directData pair1292 686 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair0686
    686 pair_query0686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair0686
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair0686
      23 27 11 15 0
      0 0 0 0
      pair_query1292.permutations pair_query0686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair0686
        1292 686 4 1 5 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query0686
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 11 15 27
        230 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1552 ordered_query1032
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 15 11 27
        226 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1556 ordered_query0764
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 11 15 23
        226 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1820 ordered_query1028
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 15 11 23
        230 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1824 ordered_query0760
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1292_0956 :
    rowColumnCheck integerGrams directData pair1292 956 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair0956
    956 pair_query0956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair0956
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair0956
      23 27 16 20 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1292.permutations pair_query0956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair0956
        1292 956 4 1 5 4 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query0956
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 20 27
        32 1 20 34 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query1367
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0834 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 16 27
        36 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1561 ordered_query1099
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 16 20 23
        36 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1825 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 20 16 23
        32 1 24 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1829 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0990 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1292_1198 :
    rowColumnCheck integerGrams directData pair1292 1198 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair1198
    1198 pair_query1198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair1198
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair1198
      23 27 21 22 0
      0 0 0 0
      pair_query1292.permutations pair_query1198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair1198
        1292 1198 4 1 5 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query1198
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 22 27
        100 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1562 ordered_query1501
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 21 27
        96 2 20 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query1434
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 21 22 23
        96 2 23 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1830 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 22 21 23
        100 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1831 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1292_1292 :
    rowColumnCheck integerGrams directData pair1292 1292 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair1292
    1292 pair_query1292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair1292
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair1292
      23 27 23 27 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1292.permutations pair_query1292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair1292
        1292 1292 4 1 5 5 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query1292
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 27 27
        0 0 23 27 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 23 27
        4 1 5 5 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 27 23
        4 1 15 15 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query1832 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 23 23
        0 0 27 23 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1836 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1832 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1292_1499 :
    rowColumnCheck integerGrams directData pair1292 1499 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair1499
    1499 pair_query1499.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair1499
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair1499
      23 27 28 29 0
      0 0 0 0
      pair_query1292.permutations pair_query1499.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair1499
        1292 1499 4 1 5 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query1499
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 29 27
        68 1 5 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 28 27
        64 1 5 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 29 23
        64 1 35 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1837 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 28 23
        68 1 25 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1838 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1015 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1292_1579 :
    rowColumnCheck integerGrams directData pair1292 1579 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair1579
    1579 pair_query1579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair1579
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair1579
      23 27 30 34 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1292.permutations pair_query1579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair1579
        1292 1579 4 1 5 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query1579
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 34 27
        2 1 20 34 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1571 ordered_query2305
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0834 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 30 27
        6 2 20 24 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query1575 ordered_query2037
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 30 34 23
        6 2 21 25 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1839 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 34 30 23
        2 1 24 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1843 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0990 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1292_1751 :
    rowColumnCheck integerGrams directData pair1292 1751 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair1751
    1751 pair_query1751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair1751
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair1751
      23 27 35 36 0
      0 0 0 0
      pair_query1292.permutations pair_query1751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair1751
        1292 1751 4 1 5 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query1751
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 36 27
        70 2 20 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query2439
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 35 27
        66 2 20 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query2372
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 35 36 23
        66 2 23 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1844 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 36 35 23
        70 2 22 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1845 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1292_1817 :
    rowColumnCheck integerGrams directData pair1292 1817 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair1817
    1817 pair_query1817.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair1817
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair1817
      23 27 37 41 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1292.permutations pair_query1817.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair1817
        1292 1817 4 1 5 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query1817
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 37 41 27
        35 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1578 ordered_query2774
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 37 27
        39 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1582 ordered_query2506
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 37 41 23
        39 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1846 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 41 37 23
        35 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1850 ordered_query2502
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1292_1954 :
    rowColumnCheck integerGrams directData pair1292 1954 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair1954
    1954 pair_query1954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair1954
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair1954
      23 27 42 43 0
      0 0 0 0
      pair_query1292.permutations pair_query1954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair1954
        1292 1954 4 1 5 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query1954
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 43 27
        103 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query2908
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 43 42 27
        99 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1584 ordered_query2841
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 42 43 23
        99 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1851 ordered_query2904
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 43 42 23
        103 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1852 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1292_2072 :
    rowColumnCheck integerGrams directData pair1292 2072 = true := by
  apply row_decoded_column integerGrams directData pair1292 pair2072
    2072 pair_query2072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1292 pair2072
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1292 pair2072
      23 27 47 51 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1292.permutations pair_query2072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1292 pair2072
        1292 2072 4 1 5 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1292 pair_query2072
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 47 51 27
        51 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1588 ordered_query3444
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 47 27
        55 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query1592 ordered_query3176
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 47 51 23
        55 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1856 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 51 47 23
        51 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1860 ordered_query3172
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
