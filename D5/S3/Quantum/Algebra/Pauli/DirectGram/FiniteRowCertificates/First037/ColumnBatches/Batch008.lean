/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch008.coefficient_1819_2258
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1819_2258 :
    rowColumnCheck integerGrams directData pair1819 2258 = true := by
  apply row_decoded_column integerGrams directData pair1819 pair2258
    2258 pair_query2258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair2258
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1819 pair2258
      37 43 61 62 0
      0 0 0 0
      pair_query1819.permutations pair_query2258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1819 pair2258
        1819 2258 64 1 7 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query1819 pair_query2258
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 62 43
        21 2 20 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query4197
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 61 43
        85 2 20 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query4130
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 61 62 37
        85 2 23 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2942 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 62 61 37
        21 2 23 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2943 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1820_0016 :
    rowColumnCheck integerGrams directData pair1820 16 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair0016
    16 pair_query0016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0016
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair0016
      37 44 0 16 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query1820.permutations pair_query0016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair0016
        1820 16 2 1 7 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0016
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 16 44
        1 1 10 7 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query2479 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 0 44
        3 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2495 ordered_query0044
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 0 16 37
        3 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2948 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 0 37
        1 1 17 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query2964 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0680 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_1820_0083 :
    rowColumnCheck integerGrams directData pair1820 83 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair0083
    83 pair_query0083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0083
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair0083
      37 44 1 17 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1820.permutations pair_query0083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair0083
        1820 83 2 1 7 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0083
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 17 44
        9 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2480 ordered_query1183
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 17 1 44
        11 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2496 ordered_query0111
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 1 17 37
        11 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2949 ordered_query1176
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 17 1 37
        9 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2965 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1820_0149 :
    rowColumnCheck integerGrams directData pair1820 149 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair0149
    149 pair_query0149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0149
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair0149
      37 44 2 18 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1820.permutations pair_query0149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair0149
        1820 149 2 1 7 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0149
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 18 44
        137 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query1250
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 2 44
        139 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2497 ordered_query0178
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 2 18 37
        139 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2950 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 18 2 37
        137 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2966 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1820_0214 :
    rowColumnCheck integerGrams directData pair1820 214 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair0214
    214 pair_query0214.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0214
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair0214
      37 44 3 19 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1820.permutations pair_query0214.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair0214
        1820 214 2 1 7 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0214
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 19 44
        129 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query1317
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 19 3 44
        131 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2498 ordered_query0245
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 3 19 37
        131 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2951 ordered_query1310
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 19 3 37
        129 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2967 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1820_0278 :
    rowColumnCheck integerGrams directData pair1820 278 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair0278
    278 pair_query0278.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0278
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair0278
      37 44 4 20 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1820.permutations pair_query0278.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair0278
        1820 278 2 1 7 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0278
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 20 44
        5 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2483 ordered_query1384
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 20 4 44
        7 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2499 ordered_query0312
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 4 20 37
        7 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2952 ordered_query1377
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 20 4 37
        5 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2968 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1820_0521 :
    rowColumnCheck integerGrams directData pair1820 521 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair0521
    521 pair_query0521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0521
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair0521
      37 44 8 21 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1820.permutations pair_query0521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair0521
        1820 521 2 1 7 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0521
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 21 44
        69 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2487 ordered_query1451
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 21 8 44
        71 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2500 ordered_query0580
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 8 21 37
        71 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2956 ordered_query1444
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 21 8 37
        69 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2969 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1820_0748 :
    rowColumnCheck integerGrams directData pair1820 748 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair0748
    748 pair_query0748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0748
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair0748
      37 44 12 22 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query1820.permutations pair_query0748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair0748
        1820 748 2 1 7 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0748
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 22 44
        65 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2491 ordered_query1518
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 22 12 44
        67 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query2501 ordered_query0848
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 12 22 37
        67 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2960 ordered_query1511
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 22 12 37
        65 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2970 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_1820_1295 :
    rowColumnCheck integerGrams directData pair1820 1295 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair1295
    1295 pair_query1295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1295
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair1295
      37 44 23 30 0
      0 0 0 0
      pair_query1820.permutations pair_query1295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair1295
        1820 1295 2 1 7 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1295
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 23 30 44
        35 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2502 ordered_query2054
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 30 23 44
        33 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2509 ordered_query1585
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 23 30 37
        33 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2971 ordered_query2047
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 30 23 37
        35 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2978 ordered_query1578
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1820_1339 :
    rowColumnCheck integerGrams directData pair1820 1339 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair1339
    1339 pair_query1339.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1339
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair1339
      37 44 24 31 0
      0 0 0 0
      pair_query1820.permutations pair_query1339.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair1339
        1820 1339 2 1 7 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1339
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 24 31 44
        43 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2503 ordered_query2121
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 31 24 44
        41 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2510 ordered_query1652
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 24 31 37
        41 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2972 ordered_query2114
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 31 24 37
        43 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2979 ordered_query1645
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1820_1382 :
    rowColumnCheck integerGrams directData pair1820 1382 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair1382
    1382 pair_query1382.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1382
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair1382
      37 44 25 32 0
      0 0 0 0
      pair_query1820.permutations pair_query1382.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair1382
        1820 1382 2 1 7 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1382
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 32 44
        171 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2504 ordered_query2188
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 32 25 44
        169 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2511 ordered_query1719
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 25 32 37
        169 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2973 ordered_query2181
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 32 25 37
        171 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2980 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1820_1424 :
    rowColumnCheck integerGrams directData pair1820 1424 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair1424
    1424 pair_query1424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1424
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair1424
      37 44 26 33 0
      0 0 0 0
      pair_query1820.permutations pair_query1424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair1424
        1820 1424 2 1 7 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1424
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 26 33 44
        163 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2505 ordered_query2255
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 33 26 44
        161 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2512 ordered_query1786
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 26 33 37
        161 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2974 ordered_query2248
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 33 26 37
        163 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2981 ordered_query1779
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1820_1465 :
    rowColumnCheck integerGrams directData pair1820 1465 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair1465
    1465 pair_query1465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1465
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair1465
      37 44 27 34 0
      0 0 0 0
      pair_query1820.permutations pair_query1465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair1465
        1820 1465 2 1 7 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1465
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 27 34 44
        39 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2506 ordered_query2322
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 34 27 44
        37 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2513 ordered_query1853
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 27 34 37
        37 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2975 ordered_query2315
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 34 27 37
        39 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2982 ordered_query1846
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1820_1505 :
    rowColumnCheck integerGrams directData pair1820 1505 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair1505
    1505 pair_query1505.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1505
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair1505
      37 44 28 35 0
      0 0 0 0
      pair_query1820.permutations pair_query1505.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair1505
        1820 1505 2 1 7 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1505
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 28 35 44
        103 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2507 ordered_query2389
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 35 28 44
        101 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2514 ordered_query1920
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 28 35 37
        101 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2976 ordered_query2382
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 35 28 37
        103 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2983 ordered_query1913
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1820_1544 :
    rowColumnCheck integerGrams directData pair1820 1544 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair1544
    1544 pair_query1544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1544
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair1544
      37 44 29 36 0
      0 0 0 0
      pair_query1820.permutations pair_query1544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair1544
        1820 1544 2 1 7 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1544
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 29 36 44
        99 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2508 ordered_query2456
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 36 29 44
        97 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2515 ordered_query1987
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 29 36 37
        97 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2977 ordered_query2449
        First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 36 29 37
        99 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2984 ordered_query1980
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1820_1820 :
    rowColumnCheck integerGrams directData pair1820 1820 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair1820
    1820 pair_query1820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1820
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair1820
      37 44 37 44 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query1820.permutations pair_query1820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair1820
        1820 1820 2 1 7 7 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1820
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 44 44
        0 0 37 44 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 37 44
        2 1 7 7 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query2523
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 37 44 37
        2 1 17 17 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query2985 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 37 37
        0 0 44 37 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2992 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2985 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_1820_2026 :
    rowColumnCheck integerGrams directData pair1820 2026 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair2026
    2026 pair_query2026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair2026
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair2026
      37 44 45 46 0
      0 0 0 0
      pair_query1820.permutations pair_query2026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair2026
        1820 2026 2 1 7 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query2026
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 46 44
        34 1 7 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query3126
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 45 44
        32 1 7 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query3059
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 45 46 37
        32 1 37 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2993 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 46 45 37
        34 1 27 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2994 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1820_2075 :
    rowColumnCheck integerGrams directData pair1820 2075 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair2075
    2075 pair_query2075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair2075
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair2075
      37 44 47 54 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1820.permutations pair_query2075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair2075
        1820 2075 2 1 7 8 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query2075
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 54 44
        16 1 30 27 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2526 ordered_query3662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 47 44
        18 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2533 ordered_query3193
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 47 54 37
        18 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2995 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 54 47 37
        16 1 37 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3002 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1500 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_1820_2201 :
    rowColumnCheck integerGrams directData pair1820 2201 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair2201
    2201 pair_query2201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair2201
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair2201
      37 44 55 56 0
      0 0 0 0
      pair_query1820.permutations pair_query2201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair2201
        1820 2201 2 1 7 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query2201
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 55 56 44
        50 2 24 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2534 ordered_query3796
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 56 55 44
        48 2 24 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2535 ordered_query3729
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 55 56 37
        48 2 27 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3003 ordered_query3789
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 56 55 37
        50 2 26 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3004 ordered_query3722
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1820_2230 :
    rowColumnCheck integerGrams directData pair1820 2230 = true := by
  apply row_decoded_column integerGrams directData pair1820 pair2230
    2230 pair_query2230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair2230
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1820 pair2230
      37 44 57 64 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query1820.permutations pair_query2230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1820 pair2230
        1820 2230 2 1 7 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query1820 pair_query2230
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 64 44
        17 1 20 37 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2536 ordered_query4332
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0837 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 57 44
        19 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query2543 ordered_query3863
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 57 64 37
        19 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3005 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 64 57 37
        17 1 27 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3012 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1110 (by decide +kernel))
  · exact scalar057_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
