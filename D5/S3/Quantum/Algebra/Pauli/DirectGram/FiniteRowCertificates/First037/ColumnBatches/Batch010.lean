/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch010
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch010.coefficient_1821_2274
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1821_2274 :
    rowColumnCheck integerGrams directData pair1821 2274 = true := by
  apply row_decoded_column integerGrams directData pair1821 pair2274
    2274 pair_query2274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair2274
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1821 pair2274
      37 45 64 66 0
      0 0 0 0
      pair_query1821.permutations pair_query2274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1821 pair2274
        1821 2274 34 1 7 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1821 pair_query2274
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 66 45
        19 2 20 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 64 45
        49 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2545 ordered_query4333
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 64 66 37
        49 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3079 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 64 37
        19 2 22 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1822_0030 :
    rowColumnCheck integerGrams directData pair1822 30 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair0030
    30 pair_query0030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0030
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair0030
      37 46 0 30 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query1822.permutations pair_query0030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair0030
        1822 30 32 1 7 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0030
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 30 46
        1 1 10 9 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query2479 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 0 46
        33 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2509 ordered_query0046
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 0 30 37
        33 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3082 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 0 37
        1 1 19 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query3112 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0760 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_1822_0097 :
    rowColumnCheck integerGrams directData pair1822 97 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair0097
    97 pair_query0097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0097
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair0097
      37 46 1 31 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1822.permutations pair_query0097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair0097
        1822 97 32 1 7 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0097
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 31 46
        9 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2480 ordered_query2123
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 31 1 46
        41 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2510 ordered_query0113
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 1 31 37
        41 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3083 ordered_query2114
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 31 1 37
        9 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3113 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1822_0163 :
    rowColumnCheck integerGrams directData pair1822 163 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair0163
    163 pair_query0163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0163
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair0163
      37 46 2 32 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1822.permutations pair_query0163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair0163
        1822 163 32 1 7 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0163
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 32 46
        137 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query2190
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 32 2 46
        169 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2511 ordered_query0180
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 2 32 37
        169 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3084 ordered_query2181
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 32 2 37
        137 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3114 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1822_0228 :
    rowColumnCheck integerGrams directData pair1822 228 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair0228
    228 pair_query0228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0228
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair0228
      37 46 3 33 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1822.permutations pair_query0228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair0228
        1822 228 32 1 7 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0228
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 33 46
        129 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query2257
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 33 3 46
        161 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2512 ordered_query0247
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 3 33 37
        161 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3085 ordered_query2248
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 33 3 37
        129 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3115 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1822_0292 :
    rowColumnCheck integerGrams directData pair1822 292 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair0292
    292 pair_query0292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0292
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair0292
      37 46 4 34 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1822.permutations pair_query0292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair0292
        1822 292 32 1 7 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0292
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 34 46
        5 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2483 ordered_query2324
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 34 4 46
        37 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2513 ordered_query0314
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 4 34 37
        37 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3086 ordered_query2315
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 34 4 37
        5 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3116 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1822_0535 :
    rowColumnCheck integerGrams directData pair1822 535 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair0535
    535 pair_query0535.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0535
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair0535
      37 46 8 35 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1822.permutations pair_query0535.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair0535
        1822 535 32 1 7 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0535
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 35 46
        69 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2487 ordered_query2391
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 35 8 46
        101 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2514 ordered_query0582
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 8 35 37
        101 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3090 ordered_query2382
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 35 8 37
        69 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3117 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1822_0762 :
    rowColumnCheck integerGrams directData pair1822 762 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair0762
    762 pair_query0762.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0762
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair0762
      37 46 12 36 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1822.permutations pair_query0762.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair0762
        1822 762 32 1 7 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0762
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 36 46
        65 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2491 ordered_query2458
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 36 12 46
        97 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2515 ordered_query0850
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 12 36 37
        97 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3094 ordered_query2449
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 36 12 37
        65 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3118 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1822_0959 :
    rowColumnCheck integerGrams directData pair1822 959 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair0959
    959 pair_query0959.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0959
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair0959
      37 46 16 23 0
      0 0 0 0
      pair_query1822.permutations pair_query0959.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair0959
        1822 959 32 1 7 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0959
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 23 46
        3 2 10 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2495 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 16 46
        35 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query1118
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 16 23 37
        35 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3098 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 16 37
        3 2 19 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1822_1010 :
    rowColumnCheck integerGrams directData pair1822 1010 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair1010
    1010 pair_query1010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1010
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair1010
      37 46 17 24 0
      0 0 0 0
      pair_query1822.permutations pair_query1010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair1010
        1822 1010 32 1 7 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1010
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 17 24 46
        11 3 7 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2496 ordered_query1654
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 24 17 46
        43 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2503 ordered_query1185
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 17 24 37
        43 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3099 ordered_query1645
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 24 17 37
        11 3 13 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3106 ordered_query1176
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1822_1060 :
    rowColumnCheck integerGrams directData pair1822 1060 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair1060
    1060 pair_query1060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1060
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair1060
      37 46 18 25 0
      0 0 0 0
      pair_query1822.permutations pair_query1060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair1060
        1822 1060 32 1 7 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1060
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 25 46
        139 3 7 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2497 ordered_query1721
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 18 46
        171 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2504 ordered_query1252
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 18 25 37
        171 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3100 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 25 18 37
        139 3 13 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3107 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1822_1109 :
    rowColumnCheck integerGrams directData pair1822 1109 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair1109
    1109 pair_query1109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1109
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair1109
      37 46 19 26 0
      0 0 0 0
      pair_query1822.permutations pair_query1109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair1109
        1822 1109 32 1 7 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1109
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 19 26 46
        131 3 7 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2498 ordered_query1788
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 26 19 46
        163 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2505 ordered_query1319
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 19 26 37
        163 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3101 ordered_query1779
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 26 19 37
        131 3 13 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3108 ordered_query1310
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1822_1157 :
    rowColumnCheck integerGrams directData pair1822 1157 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair1157
    1157 pair_query1157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1157
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair1157
      37 46 20 27 0
      0 0 0 0
      pair_query1822.permutations pair_query1157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair1157
        1822 1157 32 1 7 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1157
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 20 27 46
        7 3 7 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2499 ordered_query1855
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 27 20 46
        39 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2506 ordered_query1386
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 20 27 37
        39 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3102 ordered_query1846
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 27 20 37
        7 3 13 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3109 ordered_query1377
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1822_1204 :
    rowColumnCheck integerGrams directData pair1822 1204 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair1204
    1204 pair_query1204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1204
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair1204
      37 46 21 28 0
      0 0 0 0
      pair_query1822.permutations pair_query1204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair1204
        1822 1204 32 1 7 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1204
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 21 28 46
        71 3 7 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2500 ordered_query1922
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 28 21 46
        103 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2507 ordered_query1453
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 21 28 37
        103 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3103 ordered_query1913
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 28 21 37
        71 3 13 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3110 ordered_query1444
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1822_1250 :
    rowColumnCheck integerGrams directData pair1822 1250 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair1250
    1250 pair_query1250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1250
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair1250
      37 46 22 29 0
      0 0 0 0
      pair_query1822.permutations pair_query1250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair1250
        1822 1250 32 1 7 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1250
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 22 29 46
        67 3 7 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2501 ordered_query1989
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 29 22 46
        99 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2508 ordered_query1520
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 22 29 37
        99 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3104 ordered_query1980
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 29 22 37
        67 3 13 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3111 ordered_query1511
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1822_1822 :
    rowColumnCheck integerGrams directData pair1822 1822 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair1822
    1822 pair_query1822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1822
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair1822
      37 46 37 46 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1822.permutations pair_query1822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair1822
        1822 1822 32 1 7 7 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1822
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 46 46
        0 0 37 46 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 37 46
        32 1 7 7 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 46 37
        32 1 17 17 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3119 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 37 37
        0 0 46 37 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3128 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3119 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1822_2003 :
    rowColumnCheck integerGrams directData pair1822 2003 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair2003
    2003 pair_query2003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair2003
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair2003
      37 46 44 45 0
      0 0 0 0
      pair_query1822.permutations pair_query2003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair2003
        1822 2003 32 1 7 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query2003
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 45 46
        2 1 7 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 44 46
        34 1 7 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 45 37
        34 1 37 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 44 37
        2 1 37 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1497 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1822_2077 :
    rowColumnCheck integerGrams directData pair1822 2077 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair2077
    2077 pair_query2077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair2077
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair2077
      37 46 47 56 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1822.permutations pair_query2077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair2077
        1822 2077 32 1 7 8 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query2077
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 56 46
        16 1 30 29 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query3798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 47 46
        48 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2535 ordered_query3195
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 47 56 37
        48 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3129 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 56 47 37
        16 1 39 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3138 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1580 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1822_2188 :
    rowColumnCheck integerGrams directData pair1822 2188 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair2188
    2188 pair_query2188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair2188
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair2188
      37 46 54 55 0
      0 0 0 0
      pair_query1822.permutations pair_query2188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair2188
        1822 2188 32 1 7 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query2188
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 55 46
        18 2 24 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query3731
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 54 46
        50 2 24 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query3664
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 54 55 37
        50 2 27 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3136 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 55 54 37
        18 2 27 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3137 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1822_2232 :
    rowColumnCheck integerGrams directData pair1822 2232 = true := by
  apply row_decoded_column integerGrams directData pair1822 pair2232
    2232 pair_query2232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair2232
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1822 pair2232
      37 46 57 66 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1822.permutations pair_query2232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1822 pair2232
        1822 2232 32 1 7 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1822 pair_query2232
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 66 46
        17 1 20 39 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 66 57 46
        49 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2545 ordered_query3865
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 57 66 37
        49 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3139 ordered_query4459
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 57 37
        17 1 29 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3148 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1190 (by decide +kernel))
  · exact scalar057_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
