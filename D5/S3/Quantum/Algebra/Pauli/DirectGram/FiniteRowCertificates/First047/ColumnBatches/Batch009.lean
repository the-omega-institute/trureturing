/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch009
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch009.coefficient_2076_0023
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2076_0023 :
    rowColumnCheck integerGrams directData pair2076 23 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair0023
    23 pair_query0023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0023
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair0023
      47 55 0 23 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query2076.permutations pair_query0023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair0023
        2076 23 34 1 8 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0023
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 23 55
        17 1 10 8 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query3149 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 0 55
        51 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3172 ordered_query0055
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 0 23 47
        51 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3685 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 0 47
        17 1 18 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query3708 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0720 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_2076_0090 :
    rowColumnCheck integerGrams directData pair2076 90 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair0090
    90 pair_query0090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0090
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair0090
      47 55 1 24 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2076.permutations pair_query0090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair0090
        2076 90 34 1 8 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0090
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 1 24 55
        25 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3150 ordered_query1663
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 24 1 55
        59 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3173 ordered_query0122
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 1 24 47
        59 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3686 ordered_query1655
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 24 1 47
        25 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3709 ordered_query0114
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2076_0156 :
    rowColumnCheck integerGrams directData pair2076 156 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair0156
    156 pair_query0156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0156
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair0156
      47 55 2 25 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2076.permutations pair_query0156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair0156
        2076 156 34 1 8 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0156
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 2 25 55
        153 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3151 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 2 55
        187 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3174 ordered_query0189
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 2 25 47
        187 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3687 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 2 47
        153 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3710 ordered_query0181
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2076_0221 :
    rowColumnCheck integerGrams directData pair2076 221 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair0221
    221 pair_query0221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0221
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair0221
      47 55 3 26 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2076.permutations pair_query0221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair0221
        2076 221 34 1 8 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0221
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 26 55
        145 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3152 ordered_query1797
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 26 3 55
        179 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3175 ordered_query0256
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 3 26 47
        179 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3688 ordered_query1789
        mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 26 3 47
        145 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3711 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2076_0285 :
    rowColumnCheck integerGrams directData pair2076 285 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair0285
    285 pair_query0285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0285
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair0285
      47 55 4 27 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2076.permutations pair_query0285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair0285
        2076 285 34 1 8 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0285
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 27 55
        21 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3153 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 4 55
        55 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3176 ordered_query0323
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 4 27 47
        55 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3689 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 4 47
        21 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3712 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2076_0528 :
    rowColumnCheck integerGrams directData pair2076 528 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair0528
    528 pair_query0528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0528
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair0528
      47 55 8 28 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2076.permutations pair_query0528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair0528
        2076 528 34 1 8 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0528
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 8 28 55
        85 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3157 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 28 8 55
        119 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3177 ordered_query0591
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 8 28 47
        119 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3693 ordered_query1923
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 8 47
        85 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3713 ordered_query0583
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2076_0755 :
    rowColumnCheck integerGrams directData pair2076 755 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair0755
    755 pair_query0755.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0755
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair0755
      47 55 12 29 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2076.permutations pair_query0755.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair0755
        2076 755 34 1 8 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0755
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 29 55
        81 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 29 12 55
        115 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3178 ordered_query0859
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 12 29 47
        115 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3697 ordered_query1990
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 12 47
        81 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3714 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2076_0966 :
    rowColumnCheck integerGrams directData pair2076 966 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair0966
    966 pair_query0966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair0966
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair0966
      47 55 16 30 0
      0 0 0 0
      pair_query2076.permutations pair_query0966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair0966
        2076 966 34 1 8 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query0966
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 30 55
        19 2 10 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 16 55
        49 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3179 ordered_query1127
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 16 30 47
        49 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3701 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 16 47
        19 2 18 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3715 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2076_1017 :
    rowColumnCheck integerGrams directData pair2076 1017 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair1017
    1017 pair_query1017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1017
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair1017
      47 55 17 31 0
      0 0 0 0
      pair_query2076.permutations pair_query1017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair1017
        2076 1017 34 1 8 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1017
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 17 31 55
        27 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3166 ordered_query2132
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 31 17 55
        57 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3180 ordered_query1194
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 17 31 47
        57 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3702 ordered_query2124
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 31 17 47
        27 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3716 ordered_query1186
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2076_1067 :
    rowColumnCheck integerGrams directData pair2076 1067 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair1067
    1067 pair_query1067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair1067
      47 55 18 32 0
      0 0 0 0
      pair_query2076.permutations pair_query1067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair1067
        2076 1067 34 1 8 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1067
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 18 32 55
        155 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3167 ordered_query2199
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 32 18 55
        185 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3181 ordered_query1261
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 18 32 47
        185 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3703 ordered_query2191
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 32 18 47
        155 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3717 ordered_query1253
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2076_1116 :
    rowColumnCheck integerGrams directData pair2076 1116 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair1116
    1116 pair_query1116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1116
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair1116
      47 55 19 33 0
      0 0 0 0
      pair_query2076.permutations pair_query1116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair1116
        2076 1116 34 1 8 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1116
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 19 33 55
        147 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3168 ordered_query2266
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 33 19 55
        177 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3182 ordered_query1328
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 19 33 47
        177 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3704 ordered_query2258
        First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 33 19 47
        147 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3718 ordered_query1320
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2076_1164 :
    rowColumnCheck integerGrams directData pair2076 1164 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair1164
    1164 pair_query1164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1164
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair1164
      47 55 20 34 0
      0 0 0 0
      pair_query2076.permutations pair_query1164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair1164
        2076 1164 34 1 8 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1164
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 20 34 55
        23 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3169 ordered_query2333
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 34 20 55
        53 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3183 ordered_query1395
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 20 34 47
        53 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3705 ordered_query2325
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 34 20 47
        23 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3719 ordered_query1387
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2076_1211 :
    rowColumnCheck integerGrams directData pair2076 1211 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair1211
    1211 pair_query1211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1211
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair1211
      47 55 21 35 0
      0 0 0 0
      pair_query2076.permutations pair_query1211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair1211
        2076 1211 34 1 8 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1211
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 21 35 55
        87 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3170 ordered_query2400
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 35 21 55
        117 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3184 ordered_query1462
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 21 35 47
        117 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3706 ordered_query2392
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 35 21 47
        87 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3720 ordered_query1454
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2076_1257 :
    rowColumnCheck integerGrams directData pair2076 1257 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair1257
    1257 pair_query1257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1257
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair1257
      47 55 22 36 0
      0 0 0 0
      pair_query2076.permutations pair_query1257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair1257
        2076 1257 34 1 8 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1257
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 22 36 55
        83 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3171 ordered_query2467
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 36 22 55
        113 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3185 ordered_query1529
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 22 36 47
        113 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3707 ordered_query2459
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 36 22 47
        83 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3721 ordered_query1521
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2076_1821 :
    rowColumnCheck integerGrams directData pair2076 1821 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair1821
    1821 pair_query1821.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair1821
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair1821
      47 55 37 45 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2076.permutations pair_query1821.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair1821
        2076 1821 34 1 8 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query1821
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 45 55
        16 1 20 38 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3186 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0838 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 45 37 55
        50 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3194 ordered_query2534
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 37 45 47
        50 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3722 ordered_query3062
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 37 47
        16 1 28 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3730 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1150 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2076_2004 :
    rowColumnCheck integerGrams directData pair2076 2004 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair2004
    2004 pair_query2004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair2004
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair2004
      47 55 44 46 0
      0 0 0 0
      pair_query2076.permutations pair_query2004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair2004
        2076 2004 34 1 8 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query2004
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 46 55
        18 2 20 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 46 44 55
        48 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3195 ordered_query3003
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 44 46 47
        48 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3729 ordered_query3129
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 44 47
        18 2 22 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3731 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2076_2076 :
    rowColumnCheck integerGrams directData pair2076 2076 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair2076
    2076 pair_query2076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair2076
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair2076
      47 55 47 55 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query2076.permutations pair_query2076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair2076
        2076 2076 34 1 8 8 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query2076
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 55 55
        0 0 47 55 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 47 55
        34 1 8 8 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 55 47
        34 1 18 18 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3732 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 47 47
        0 0 55 47 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3740 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3732 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_2076_2189 :
    rowColumnCheck integerGrams directData pair2076 2189 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair2189
    2189 pair_query2189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair2189
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair2189
      47 55 54 56 0
      0 0 0 0
      pair_query2076.permutations pair_query2189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair2189
        2076 2189 34 1 8 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query2189
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 56 55
        2 1 8 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 54 55
        32 1 8 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 56 47
        32 1 28 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 54 47
        2 1 28 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1138 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2076_2231 :
    rowColumnCheck integerGrams directData pair2076 2231 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair2231
    2231 pair_query2231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair2231
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair2231
      47 55 57 65 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2076.permutations pair_query2231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair2231
        2076 2231 34 1 8 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query2231
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 65 55
        1 1 20 38 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3206 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0838 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 65 57 55
        35 2 20 24 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3214 ordered_query3874
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 57 65 47
        35 2 21 25 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3742 ordered_query4402
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 57 47
        1 1 28 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3750 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1150 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2076_2274 :
    rowColumnCheck integerGrams directData pair2076 2274 = true := by
  apply row_decoded_column integerGrams directData pair2076 pair2274
    2274 pair_query2274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2076 pair2274
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2076 pair2274
      47 55 64 66 0
      0 0 0 0
      pair_query2076.permutations pair_query2274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2076 pair2274
        2076 2274 34 1 8 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2076 pair_query2274
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 64 66 55
        3 2 20 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3213 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 66 64 55
        33 2 20 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3215 ordered_query4343
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 64 66 47
        33 2 22 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3749 ordered_query4469
        First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 64 47
        3 2 22 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3751 ordered_query4335
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
