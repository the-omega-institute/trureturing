/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch006.coefficient_1817_2264
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1817_2264 :
    rowColumnCheck integerGrams directData pair1817 2264 = true := by
  apply row_decoded_column integerGrams directData pair1817 pair2264
    2264 pair_query2264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1817 pair2264
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1817 pair2264
      37 41 62 63 0
      0 0 0 0
      pair_query1817.permutations pair_query2264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1817 pair2264
        1817 2264 4 1 7 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1817 pair_query2264
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 63 41
        85 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query4262
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 62 41
        81 2 20 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2542 ordered_query4195
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 62 63 37
        81 2 23 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2809 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 63 62 37
        85 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2810 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1818_0008 :
    rowColumnCheck integerGrams directData pair1818 8 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair0008
    8 pair_query0008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair0008
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair0008
      37 42 0 8 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query1818.permutations pair_query0008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair0008
        1818 8 68 1 7 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query0008
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 8 42
        1 1 10 5 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query2479 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 0 42
        69 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2487 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 8 37
        69 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2814 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 0 37
        1 1 15 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query2822 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0600 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_1818_0075 :
    rowColumnCheck integerGrams directData pair1818 75 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair0075
    75 pair_query0075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair0075
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair0075
      37 42 1 9 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1818.permutations pair_query0075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair0075
        1818 75 68 1 7 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query0075
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 9 42
        9 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2480 ordered_query0645
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 9 1 42
        77 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2488 ordered_query0109
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 1 9 37
        77 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2815 ordered_query0640
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 9 1 37
        9 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2823 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1818_0141 :
    rowColumnCheck integerGrams directData pair1818 141 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair0141
    141 pair_query0141.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair0141
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair0141
      37 42 2 10 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1818.permutations pair_query0141.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair0141
        1818 141 68 1 7 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query0141
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 10 42
        137 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query0712
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 10 2 42
        205 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2489 ordered_query0176
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 2 10 37
        205 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2816 ordered_query0707
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 10 2 37
        137 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2824 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1818_0206 :
    rowColumnCheck integerGrams directData pair1818 206 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair0206
    206 pair_query0206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair0206
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair0206
      37 42 3 11 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1818.permutations pair_query0206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair0206
        1818 206 68 1 7 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query0206
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 11 42
        129 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query0779
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 11 3 42
        197 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2490 ordered_query0243
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 3 11 37
        197 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2817 ordered_query0774
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 11 3 37
        129 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2825 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1818_0270 :
    rowColumnCheck integerGrams directData pair1818 270 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair0270
    270 pair_query0270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair0270
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair0270
      37 42 4 12 0
      0 0 0 0
      pair_query1818.permutations pair_query0270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair0270
        1818 270 68 1 7 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query0270
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 12 42
        5 2 10 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2483 ordered_query0846
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 4 42
        65 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2491 ordered_query0310
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 4 12 37
        65 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2818 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 12 4 37
        5 2 18 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2826 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1818_0333 :
    rowColumnCheck integerGrams directData pair1818 333 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair0333
    333 pair_query0333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair0333
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair0333
      37 42 5 13 0
      0 0 0 0
      pair_query1818.permutations pair_query0333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair0333
        1818 333 68 1 7 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query0333
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 5 13 42
        13 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2484 ordered_query0913
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 13 5 42
        73 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2492 ordered_query0377
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 5 13 37
        73 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2819 ordered_query0908
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 13 5 37
        13 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2827 ordered_query0372
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1818_0395 :
    rowColumnCheck integerGrams directData pair1818 395 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair0395
    395 pair_query0395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair0395
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair0395
      37 42 6 14 0
      0 0 0 0
      pair_query1818.permutations pair_query0395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair0395
        1818 395 68 1 7 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query0395
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 6 14 42
        141 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2485 ordered_query0980
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 14 6 42
        201 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2493 ordered_query0444
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 6 14 37
        201 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2820 ordered_query0975
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 14 6 37
        141 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2828 ordered_query0439
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1818_0456 :
    rowColumnCheck integerGrams directData pair1818 456 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair0456
    456 pair_query0456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair0456
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair0456
      37 42 7 15 0
      0 0 0 0
      pair_query1818.permutations pair_query0456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair0456
        1818 456 68 1 7 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query0456
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 7 15 42
        133 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2486 ordered_query1047
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 15 7 42
        193 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2494 ordered_query0511
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 7 15 37
        193 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2821 ordered_query1042
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 15 7 37
        133 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2829 ordered_query0506
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1818_0957 :
    rowColumnCheck integerGrams directData pair1818 957 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair0957
    957 pair_query0957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair0957
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair0957
      37 42 16 21 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1818.permutations pair_query0957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair0957
        1818 957 68 1 7 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query0957
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 21 42
        3 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2495 ordered_query1449
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 21 16 42
        71 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2500 ordered_query1114
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 16 21 37
        71 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2830 ordered_query1444
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 21 16 37
        3 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2835 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1818_1152 :
    rowColumnCheck integerGrams directData pair1818 1152 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair1152
    1152 pair_query1152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair1152
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair1152
      37 42 20 22 0
      0 0 0 0
      pair_query1818.permutations pair_query1152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair1152
        1818 1152 68 1 7 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query1152
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 20 22 42
        7 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2499 ordered_query1516
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 22 20 42
        67 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2501 ordered_query1382
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 20 22 37
        67 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2834 ordered_query1511
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 22 20 37
        7 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2836 ordered_query1377
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1818_1293 :
    rowColumnCheck integerGrams directData pair1818 1293 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair1293
    1293 pair_query1293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair1293
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair1293
      37 42 23 28 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1818.permutations pair_query1293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair1293
        1818 1293 68 1 7 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query1293
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 28 42
        35 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query1918
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 28 23 42
        103 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2507 ordered_query1583
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 23 28 37
        103 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2837 ordered_query1913
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 28 23 37
        35 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2842 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1818_1460 :
    rowColumnCheck integerGrams directData pair1818 1460 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair1460
    1460 pair_query1460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair1460
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair1460
      37 42 27 29 0
      0 0 0 0
      pair_query1818.permutations pair_query1460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair1460
        1818 1460 68 1 7 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query1460
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 27 29 42
        39 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2506 ordered_query1985
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 29 27 42
        99 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2508 ordered_query1851
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 27 29 37
        99 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2841 ordered_query1980
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 29 27 37
        39 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2843 ordered_query1846
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1818_1580 :
    rowColumnCheck integerGrams directData pair1818 1580 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair1580
    1580 pair_query1580.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair1580
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair1580
      37 42 30 35 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1818.permutations pair_query1580.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair1580
        1818 1580 68 1 7 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query1580
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 35 42
        33 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2509 ordered_query2387
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 35 30 42
        101 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2514 ordered_query2052
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 30 35 37
        101 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2844 ordered_query2382
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 35 30 37
        33 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2849 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1818_1719 :
    rowColumnCheck integerGrams directData pair1818 1719 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair1719
    1719 pair_query1719.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair1719
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair1719
      37 42 34 36 0
      0 0 0 0
      pair_query1818.permutations pair_query1719.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair1719
        1818 1719 68 1 7 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query1719
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 34 36 42
        37 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2513 ordered_query2454
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 36 34 42
        97 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2515 ordered_query2320
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 34 36 37
        97 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2848 ordered_query2449
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 36 34 37
        37 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2850 ordered_query2315
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1818_1818 :
    rowColumnCheck integerGrams directData pair1818 1818 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair1818
    1818 pair_query1818.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair1818
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair1818
      37 42 37 42 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1818.permutations pair_query1818.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair1818
        1818 1818 68 1 7 7 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query1818
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 42 42
        0 0 37 42 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2521 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 37 42
        68 1 7 7 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 42 37
        68 1 17 17 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query2851 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 37 37
        0 0 42 37 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2856 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2851 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1818_1929 :
    rowColumnCheck integerGrams directData pair1818 1929 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair1929
    1929 pair_query1929.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair1929
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair1929
      37 42 41 43 0
      0 0 0 0
      pair_query1818.permutations pair_query1929.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair1929
        1818 1929 68 1 7 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query1929
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 43 42
        4 1 7 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 41 42
        64 1 7 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 43 37
        64 1 27 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2855 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 41 37
        4 1 27 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1818_2073 :
    rowColumnCheck integerGrams directData pair1818 2073 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair2073
    2073 pair_query2073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair2073
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair2073
      37 42 47 52 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1818.permutations pair_query2073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair2073
        1818 2073 68 1 7 8 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query2073
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 52 42
        16 1 30 25 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 47 42
        84 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2531 ordered_query3191
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 47 52 37
        84 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2861 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 47 37
        16 1 35 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2866 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1420 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1818_2144 :
    rowColumnCheck integerGrams directData pair1818 2144 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair2144
    2144 pair_query2144.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair2144
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair2144
      37 42 51 53 0
      0 0 0 0
      pair_query1818.permutations pair_query2144.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair2144
        1818 2144 68 1 7 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query2144
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 53 42
        20 2 24 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query3593
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 51 42
        80 2 24 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query3459
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 51 53 37
        80 2 26 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2865 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 53 51 37
        20 2 26 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2867 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1818_2228 :
    rowColumnCheck integerGrams directData pair1818 2228 = true := by
  apply row_decoded_column integerGrams directData pair1818 pair2228
    2228 pair_query2228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair2228
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1818 pair2228
      37 42 57 62 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1818.permutations pair_query2228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1818 pair2228
        1818 2228 68 1 7 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1818 pair_query2228
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 62 42
        17 1 20 35 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query4196
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 57 42
        85 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2541 ordered_query3861
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 57 62 37
        85 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2871 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 62 57 37
        17 1 25 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2876 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1030 (by decide +kernel))
  · exact scalar057_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
