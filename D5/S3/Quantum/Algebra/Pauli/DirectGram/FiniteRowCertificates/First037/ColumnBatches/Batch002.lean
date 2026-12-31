/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch002.coefficient_1813_2277
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1813_2277 :
    rowColumnCheck integerGrams directData pair1813 2277 = true := by
  apply row_decoded_column integerGrams directData pair1813 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1813 pair2277
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1813 pair2277
      37 37 66 66 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1813.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1813 pair2277
        1813 2277 0 0 37 66 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1813 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_2545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 66 37
        49 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query2545 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1814_0001 :
    rowColumnCheck integerGrams directData pair1814 1 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair0001
    1 pair_query0001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair0001
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair0001
      37 38 0 1 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query1814.permutations pair_query0001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair0001
        1814 1 8 1 7 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query0001
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 1 38
        1 1 10 1 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query2479 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 0 38
        9 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2480 ordered_query0038
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 0 1 37
        9 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2546 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 0 37
        1 1 11 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query2547 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0440 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_1814_0134 :
    rowColumnCheck integerGrams directData pair1814 134 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair0134
    134 pair_query0134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair0134
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair0134
      37 38 2 3 0
      0 0 0 0
      pair_query1814.permutations pair_query0134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair0134
        1814 134 8 1 7 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query0134
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 3 38
        137 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query0239
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 2 38
        129 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query0172
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 2 3 37
        129 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2548 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 3 2 37
        137 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2549 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1814_0263 :
    rowColumnCheck integerGrams directData pair1814 263 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair0263
    263 pair_query0263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair0263
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair0263
      37 38 4 5 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1814.permutations pair_query0263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair0263
        1814 263 8 1 7 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query0263
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 5 38
        5 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2483 ordered_query0373
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 5 4 38
        13 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2484 ordered_query0306
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 4 5 37
        13 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2550 ordered_query0372
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 5 4 37
        5 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2551 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1814_0388 :
    rowColumnCheck integerGrams directData pair1814 388 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair0388
    388 pair_query0388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair0388
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair0388
      37 38 6 7 0
      0 0 0 0
      pair_query1814.permutations pair_query0388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair0388
        1814 388 8 1 7 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query0388
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 6 7 38
        141 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2485 ordered_query0507
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 7 6 38
        133 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2486 ordered_query0440
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 6 7 37
        133 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2552 ordered_query0506
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 7 6 37
        141 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2553 ordered_query0439
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1814_0509 :
    rowColumnCheck integerGrams directData pair1814 509 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair0509
    509 pair_query0509.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair0509
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair0509
      37 38 8 9 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1814.permutations pair_query0509.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair0509
        1814 509 8 1 7 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query0509
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 9 38
        69 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2487 ordered_query0641
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 9 8 38
        77 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2488 ordered_query0574
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 8 9 37
        77 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2554 ordered_query0640
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 9 8 37
        69 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2555 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1814_0626 :
    rowColumnCheck integerGrams directData pair1814 626 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair0626
    626 pair_query0626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair0626
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair0626
      37 38 10 11 0
      0 0 0 0
      pair_query1814.permutations pair_query0626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair0626
        1814 626 8 1 7 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query0626
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 10 11 38
        205 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2489 ordered_query0775
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 11 10 38
        197 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2490 ordered_query0708
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 10 11 37
        197 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2556 ordered_query0774
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 11 10 37
        205 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2557 ordered_query0707
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1814_0739 :
    rowColumnCheck integerGrams directData pair1814 739 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair0739
    739 pair_query0739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair0739
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair0739
      37 38 12 13 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1814.permutations pair_query0739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair0739
        1814 739 8 1 7 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query0739
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 13 38
        65 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2491 ordered_query0909
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 13 12 38
        73 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2492 ordered_query0842
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 12 13 37
        73 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2558 ordered_query0908
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 13 12 37
        65 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2559 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1814_0848 :
    rowColumnCheck integerGrams directData pair1814 848 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair0848
    848 pair_query0848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair0848
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair0848
      37 38 14 15 0
      0 0 0 0
      pair_query1814.permutations pair_query0848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair0848
        1814 848 8 1 7 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query0848
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 14 15 38
        201 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2493 ordered_query1043
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 15 14 38
        193 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2494 ordered_query0976
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 14 15 37
        193 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2560 ordered_query1042
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 15 14 37
        201 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2561 ordered_query0975
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1814_0953 :
    rowColumnCheck integerGrams directData pair1814 953 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair0953
    953 pair_query0953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair0953
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair0953
      37 38 16 17 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1814.permutations pair_query0953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair0953
        1814 953 8 1 7 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query0953
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 17 38
        3 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2495 ordered_query1177
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 17 16 38
        11 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2496 ordered_query1110
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 16 17 37
        11 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2562 ordered_query1176
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 17 16 37
        3 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2563 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1814_1054 :
    rowColumnCheck integerGrams directData pair1814 1054 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair1054
    1054 pair_query1054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair1054
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair1054
      37 38 18 19 0
      0 0 0 0
      pair_query1814.permutations pair_query1054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair1054
        1814 1054 8 1 7 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query1054
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 19 38
        139 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2497 ordered_query1311
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 19 18 38
        131 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2498 ordered_query1244
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 18 19 37
        131 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2564 ordered_query1310
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 19 18 37
        139 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2565 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1814_1289 :
    rowColumnCheck integerGrams directData pair1814 1289 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair1289
    1289 pair_query1289.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair1289
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair1289
      37 38 23 24 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1814.permutations pair_query1289.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair1289
        1814 1289 8 1 7 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query1289
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 24 38
        35 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query1646
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 24 23 38
        43 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2503 ordered_query1579
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 23 24 37
        43 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2569 ordered_query1645
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 24 23 37
        35 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2570 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1814_1376 :
    rowColumnCheck integerGrams directData pair1814 1376 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair1376
    1376 pair_query1376.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair1376
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair1376
      37 38 25 26 0
      0 0 0 0
      pair_query1814.permutations pair_query1376.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair1376
        1814 1376 8 1 7 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query1376
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 26 38
        171 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2504 ordered_query1780
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 26 25 38
        163 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2505 ordered_query1713
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 25 26 37
        163 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2571 ordered_query1779
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 26 25 37
        171 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2572 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1814_1576 :
    rowColumnCheck integerGrams directData pair1814 1576 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair1576
    1576 pair_query1576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair1576
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair1576
      37 38 30 31 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1814.permutations pair_query1576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair1576
        1814 1576 8 1 7 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query1576
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 31 38
        33 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2509 ordered_query2115
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 31 30 38
        41 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2510 ordered_query2048
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 30 31 37
        41 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2576 ordered_query2114
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 31 30 37
        33 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2577 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1814_1649 :
    rowColumnCheck integerGrams directData pair1814 1649 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair1649
    1649 pair_query1649.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair1649
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair1649
      37 38 32 33 0
      0 0 0 0
      pair_query1814.permutations pair_query1649.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair1649
        1814 1649 8 1 7 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query1649
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 32 33 38
        169 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2511 ordered_query2249
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 33 32 38
        161 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2512 ordered_query2182
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 32 33 37
        161 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2578 ordered_query2248
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 33 32 37
        169 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2579 ordered_query2181
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1814_1814 :
    rowColumnCheck integerGrams directData pair1814 1814 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair1814
    1814 pair_query1814.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair1814
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair1814
      37 38 37 38 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1814.permutations pair_query1814.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair1814
        1814 1814 8 1 7 7 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query1814
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 38 38
        0 0 37 38 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 37 38
        8 1 7 7 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 38 37
        8 1 17 17 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query2583 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 37 37
        0 0 38 37 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2584 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2583 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1814_1873 :
    rowColumnCheck integerGrams directData pair1814 1873 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair1873
    1873 pair_query1873.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair1873
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair1873
      37 38 39 40 0
      0 0 0 0
      pair_query1814.permutations pair_query1873.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair1873
        1814 1873 8 1 7 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query1873
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 40 38
        136 1 7 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 39 38
        128 1 7 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 40 37
        128 1 37 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2585 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 39 37
        136 1 27 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2586 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1814_2069 :
    rowColumnCheck integerGrams directData pair1814 2069 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair2069
    2069 pair_query2069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair2069
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair2069
      37 38 47 48 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1814.permutations pair_query2069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair2069
        1814 2069 8 1 7 8 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query2069
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 48 38
        16 1 30 21 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query3254
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 47 38
        24 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2527 ordered_query3187
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 47 48 37
        24 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2593 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 48 47 37
        16 1 31 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2594 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1260 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1814_2108 :
    rowColumnCheck integerGrams directData pair1814 2108 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair2108
    2108 pair_query2108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair2108
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair2108
      37 38 49 50 0
      0 0 0 0
      pair_query1814.permutations pair_query2108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair2108
        1814 2108 8 1 7 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query2108
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 50 38
        152 2 24 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query3388
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 49 38
        144 2 24 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2529 ordered_query3321
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 49 50 37
        144 2 27 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2595 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 50 49 37
        152 2 26 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2596 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1814_2224 :
    rowColumnCheck integerGrams directData pair1814 2224 = true := by
  apply row_decoded_column integerGrams directData pair1814 pair2224
    2224 pair_query2224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1814 pair2224
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1814 pair2224
      37 38 57 58 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1814.permutations pair_query2224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1814 pair2224
        1814 2224 8 1 7 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1814 pair_query2224
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 58 38
        17 1 20 31 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query3924
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0831 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 57 38
        25 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2537 ordered_query3857
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 57 58 37
        25 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2603 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 58 57 37
        17 1 21 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2604 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0870 (by decide +kernel))
  · exact scalar057_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
