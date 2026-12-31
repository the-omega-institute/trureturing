/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch003.coefficient_2070_0002
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2070_0002 :
    rowColumnCheck integerGrams directData pair2070 2 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair0002
    2 pair_query0002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair0002
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair0002
      47 49 0 2 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query2070.permutations pair_query0002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair0002
        2070 2 136 1 8 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query0002
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 2 49
        17 1 10 2 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query3149 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 2 0 49
        153 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3151 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 2 47
        153 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query0181
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 0 47
        17 1 12 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query3285 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0480 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_2070_0069 :
    rowColumnCheck integerGrams directData pair2070 69 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair0069
    69 pair_query0069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair0069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair0069
      47 49 1 3 0
      0 0 0 0
      pair_query2070.permutations pair_query0069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair0069
        2070 69 136 1 8 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query0069
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 1 3 49
        25 2 10 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3150 ordered_query0250
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 1 49
        145 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3152 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 3 47
        145 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 3 1 47
        25 2 18 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3286 ordered_query0114
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2070_0264 :
    rowColumnCheck integerGrams directData pair2070 264 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair0264
    264 pair_query0264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair0264
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair0264
      47 49 4 6 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2070.permutations pair_query0264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair0264
        2070 264 136 1 8 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query0264
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 6 49
        21 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3153 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 6 4 49
        157 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3155 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 6 47
        157 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3287 ordered_query0449
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 4 47
        21 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3289 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2070_0327 :
    rowColumnCheck integerGrams directData pair2070 327 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair0327
    327 pair_query0327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair0327
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair0327
      47 49 5 7 0
      0 0 0 0
      pair_query2070.permutations pair_query0327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair0327
        2070 327 136 1 8 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query0327
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 5 7 49
        29 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3154 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 7 5 49
        149 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3156 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 7 47
        149 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3288 ordered_query0516
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 5 47
        29 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3290 ordered_query0382
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2070_0510 :
    rowColumnCheck integerGrams directData pair2070 510 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair0510
    510 pair_query0510.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair0510
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair0510
      47 49 8 10 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2070.permutations pair_query0510.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair0510
        2070 510 136 1 8 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query0510
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 8 10 49
        85 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3157 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 10 8 49
        221 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3159 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 10 47
        221 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3291 ordered_query0717
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 8 47
        85 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3293 ordered_query0583
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2070_0569 :
    rowColumnCheck integerGrams directData pair2070 569 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair0569
    569 pair_query0569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair0569
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair0569
      47 49 9 11 0
      0 0 0 0
      pair_query2070.permutations pair_query0569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair0569
        2070 569 136 1 8 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query0569
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 9 11 49
        93 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3158 ordered_query0786
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 11 9 49
        213 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3160 ordered_query0652
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 9 11 47
        213 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3292 ordered_query0784
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 11 9 47
        93 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3294 ordered_query0650
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2070_0740 :
    rowColumnCheck integerGrams directData pair2070 740 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair0740
    740 pair_query0740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair0740
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair0740
      47 49 12 14 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2070.permutations pair_query0740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair0740
        2070 740 136 1 8 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query0740
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 14 49
        81 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 14 12 49
        217 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3163 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 14 47
        217 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3295 ordered_query0985
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 12 47
        81 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3297 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2070_0795 :
    rowColumnCheck integerGrams directData pair2070 795 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair0795
    795 pair_query0795.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair0795
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair0795
      47 49 13 15 0
      0 0 0 0
      pair_query2070.permutations pair_query0795.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair0795
        2070 795 136 1 8 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query0795
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 13 15 49
        89 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3162 ordered_query1054
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 15 13 49
        209 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3164 ordered_query0920
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 13 15 47
        209 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3296 ordered_query1052
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 15 13 47
        89 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3298 ordered_query0918
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2070_0954 :
    rowColumnCheck integerGrams directData pair2070 954 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair0954
    954 pair_query0954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair0954
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair0954
      47 49 16 18 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2070.permutations pair_query0954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair0954
        2070 954 136 1 8 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query0954
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 18 49
        19 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 18 16 49
        155 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3167 ordered_query1121
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 16 18 47
        155 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3299 ordered_query1253
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 16 47
        19 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2070_1005 :
    rowColumnCheck integerGrams directData pair2070 1005 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair1005
    1005 pair_query1005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair1005
      47 49 17 19 0
      0 0 0 0
      pair_query2070.permutations pair_query1005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair1005
        2070 1005 136 1 8 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1005
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 17 19 49
        27 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3166 ordered_query1322
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 19 17 49
        147 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3168 ordered_query1188
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 17 19 47
        147 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3300 ordered_query1320
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 19 17 47
        27 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3302 ordered_query1186
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2070_1290 :
    rowColumnCheck integerGrams directData pair2070 1290 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair1290
    1290 pair_query1290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1290
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair1290
      47 49 23 25 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2070.permutations pair_query1290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair1290
        2070 1290 136 1 8 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1290
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 25 49
        51 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3172 ordered_query1724
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 23 49
        187 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3174 ordered_query1590
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 23 25 47
        187 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3306 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 25 23 47
        51 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3308 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2070_1334 :
    rowColumnCheck integerGrams directData pair2070 1334 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair1334
    1334 pair_query1334.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1334
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair1334
      47 49 24 26 0
      0 0 0 0
      pair_query2070.permutations pair_query1334.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair1334
        2070 1334 136 1 8 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1334
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 24 26 49
        59 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3173 ordered_query1791
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 24 49
        179 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3175 ordered_query1657
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 24 26 47
        179 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3307 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 26 24 47
        59 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3309 ordered_query1655
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2070_1577 :
    rowColumnCheck integerGrams directData pair2070 1577 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair1577
    1577 pair_query1577.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1577
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair1577
      47 49 30 32 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2070.permutations pair_query1577.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair1577
        2070 1577 136 1 8 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1577
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 32 49
        49 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3179 ordered_query2193
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 32 30 49
        185 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3181 ordered_query2059
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 30 32 47
        185 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3313 ordered_query2191
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 32 30 47
        49 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3315 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2070_1614 :
    rowColumnCheck integerGrams directData pair2070 1614 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair1614
    1614 pair_query1614.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1614
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair1614
      47 49 31 33 0
      0 0 0 0
      pair_query2070.permutations pair_query1614.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair1614
        2070 1614 136 1 8 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1614
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 31 33 49
        57 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3180 ordered_query2260
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 33 31 49
        177 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3182 ordered_query2126
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 31 33 47
        177 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3314 ordered_query2258
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 33 31 47
        57 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3316 ordered_query2124
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2070_1815 :
    rowColumnCheck integerGrams directData pair2070 1815 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair1815
    1815 pair_query1815.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1815
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair1815
      47 49 37 39 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2070.permutations pair_query1815.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair1815
        2070 1815 136 1 8 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1815
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 39 49
        16 1 20 32 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3186 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0832 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 39 37 49
        152 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3188 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 39 47
        152 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3320 ordered_query2660
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 37 47
        16 1 22 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3322 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0910 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2070_1845 :
    rowColumnCheck integerGrams directData pair2070 1845 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair1845
    1845 pair_query1845.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1845
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair1845
      47 49 38 40 0
      0 0 0 0
      pair_query2070.permutations pair_query1845.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair1845
        2070 1845 136 1 8 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1845
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 40 49
        24 2 20 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3187 ordered_query2729
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 38 49
        144 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query2595
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 38 40 47
        144 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3321 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 40 38 47
        24 2 22 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3323 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2070_2070 :
    rowColumnCheck integerGrams directData pair2070 2070 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair2070
    2070 pair_query2070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair2070
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair2070
      47 49 47 49 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query2070.permutations pair_query2070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair2070
        2070 2070 136 1 8 8 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query2070
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 49 49
        0 0 47 49 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 47 49
        136 1 8 8 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 49 47
        136 1 18 18 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 47 47
        0 0 49 47 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3332 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3330 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_2070_2090 :
    rowColumnCheck integerGrams directData pair2070 2090 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair2090
    2090 pair_query2090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair2090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair2090
      47 49 48 50 0
      0 0 0 0
      pair_query2070.permutations pair_query2090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair2090
        2070 2090 136 1 8 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query2090
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 50 49
        8 1 8 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 48 49
        128 1 8 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 50 47
        128 1 28 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 48 47
        8 1 28 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1138 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2070_2225 :
    rowColumnCheck integerGrams directData pair2070 2225 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair2225
    2225 pair_query2225.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair2225
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair2225
      47 49 57 59 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2070.permutations pair_query2225.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair2225
        2070 2225 136 1 8 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query2225
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 59 49
        1 1 20 32 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3206 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0832 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 59 57 49
        137 2 20 24 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3208 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 59 47
        137 2 21 25 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3340 ordered_query4000
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 57 47
        1 1 22 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3342 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0910 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2070_2235 :
    rowColumnCheck integerGrams directData pair2070 2235 = true := by
  apply row_decoded_column integerGrams directData pair2070 pair2235
    2235 pair_query2235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair2235
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2070 pair2235
      47 49 58 60 0
      0 0 0 0
      pair_query2070.permutations pair_query2235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2070 pair2235
        2070 2235 136 1 8 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2070 pair_query2235
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 58 60 49
        9 2 20 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3207 ordered_query4069
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 60 58 49
        129 2 20 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3209 ordered_query3935
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 58 60 47
        129 2 22 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3341 ordered_query4067
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 60 58 47
        9 2 22 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3343 ordered_query3933
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
