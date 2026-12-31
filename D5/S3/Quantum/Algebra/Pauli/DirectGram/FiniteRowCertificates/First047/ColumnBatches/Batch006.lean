/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch006.coefficient_2073_0008
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2073_0008 :
    rowColumnCheck integerGrams directData pair2073 8 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair0008
    8 pair_query0008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0008
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair0008
      47 52 0 8 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query2073.permutations pair_query0008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair0008
        2073 8 68 1 8 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0008
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 8 52
        17 1 10 5 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query3149 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 8 0 52
        85 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3157 ordered_query0052
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 0 8 47
        85 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3484 ordered_query0583
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 0 47
        17 1 15 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query3492 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0600 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_2073_0075 :
    rowColumnCheck integerGrams directData pair2073 75 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair0075
    75 pair_query0075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0075
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair0075
      47 52 1 9 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2073.permutations pair_query0075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair0075
        2073 75 68 1 8 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0075
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 1 9 52
        25 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3150 ordered_query0655
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 9 1 52
        93 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3158 ordered_query0119
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 1 9 47
        93 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3485 ordered_query0650
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 9 1 47
        25 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3493 ordered_query0114
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2073_0141 :
    rowColumnCheck integerGrams directData pair2073 141 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair0141
    141 pair_query0141.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0141
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair0141
      47 52 2 10 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2073.permutations pair_query0141.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair0141
        2073 141 68 1 8 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0141
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 2 10 52
        153 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3151 ordered_query0722
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 10 2 52
        221 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3159 ordered_query0186
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 2 10 47
        221 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3486 ordered_query0717
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 10 2 47
        153 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3494 ordered_query0181
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2073_0206 :
    rowColumnCheck integerGrams directData pair2073 206 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair0206
    206 pair_query0206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0206
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair0206
      47 52 3 11 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2073.permutations pair_query0206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair0206
        2073 206 68 1 8 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0206
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 11 52
        145 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3152 ordered_query0789
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 11 3 52
        213 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3160 ordered_query0253
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 3 11 47
        213 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3487 ordered_query0784
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 11 3 47
        145 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3495 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2073_0270 :
    rowColumnCheck integerGrams directData pair2073 270 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair0270
    270 pair_query0270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0270
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair0270
      47 52 4 12 0
      0 0 0 0
      pair_query2073.permutations pair_query0270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair0270
        2073 270 68 1 8 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0270
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 12 52
        21 2 10 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3153 ordered_query0856
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 4 52
        81 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query0320
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 4 12 47
        81 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3488 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 12 4 47
        21 2 18 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3496 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2073_0333 :
    rowColumnCheck integerGrams directData pair2073 333 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair0333
    333 pair_query0333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0333
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair0333
      47 52 5 13 0
      0 0 0 0
      pair_query2073.permutations pair_query0333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair0333
        2073 333 68 1 8 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0333
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 5 13 52
        29 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3154 ordered_query0923
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 13 5 52
        89 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3162 ordered_query0387
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 5 13 47
        89 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3489 ordered_query0918
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 13 5 47
        29 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3497 ordered_query0382
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2073_0395 :
    rowColumnCheck integerGrams directData pair2073 395 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair0395
    395 pair_query0395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0395
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair0395
      47 52 6 14 0
      0 0 0 0
      pair_query2073.permutations pair_query0395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair0395
        2073 395 68 1 8 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0395
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 6 14 52
        157 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3155 ordered_query0990
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 14 6 52
        217 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3163 ordered_query0454
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 6 14 47
        217 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3490 ordered_query0985
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 14 6 47
        157 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3498 ordered_query0449
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2073_0456 :
    rowColumnCheck integerGrams directData pair2073 456 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair0456
    456 pair_query0456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0456
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair0456
      47 52 7 15 0
      0 0 0 0
      pair_query2073.permutations pair_query0456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair0456
        2073 456 68 1 8 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0456
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 7 15 52
        149 3 7 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3156 ordered_query1057
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 15 7 52
        209 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3164 ordered_query0521
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 7 15 47
        209 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3491 ordered_query1052
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 15 7 47
        149 3 12 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3499 ordered_query0516
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2073_0957 :
    rowColumnCheck integerGrams directData pair2073 957 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair0957
    957 pair_query0957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0957
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair0957
      47 52 16 21 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2073.permutations pair_query0957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair0957
        2073 957 68 1 8 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0957
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 21 52
        19 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query1459
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 21 16 52
        87 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3170 ordered_query1124
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 16 21 47
        87 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3500 ordered_query1454
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 21 16 47
        19 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3505 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2073_1152 :
    rowColumnCheck integerGrams directData pair2073 1152 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair1152
    1152 pair_query1152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1152
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair1152
      47 52 20 22 0
      0 0 0 0
      pair_query2073.permutations pair_query1152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair1152
        2073 1152 68 1 8 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1152
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 20 22 52
        23 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3169 ordered_query1526
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 22 20 52
        83 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3171 ordered_query1392
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 20 22 47
        83 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3504 ordered_query1521
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 22 20 47
        23 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3506 ordered_query1387
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2073_1293 :
    rowColumnCheck integerGrams directData pair2073 1293 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair1293
    1293 pair_query1293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1293
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair1293
      47 52 23 28 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2073.permutations pair_query1293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair1293
        2073 1293 68 1 8 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1293
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 28 52
        51 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3172 ordered_query1928
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 28 23 52
        119 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3177 ordered_query1593
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 23 28 47
        119 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3507 ordered_query1923
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 28 23 47
        51 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3512 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2073_1460 :
    rowColumnCheck integerGrams directData pair2073 1460 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair1460
    1460 pair_query1460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1460
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair1460
      47 52 27 29 0
      0 0 0 0
      pair_query2073.permutations pair_query1460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair1460
        2073 1460 68 1 8 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1460
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 29 52
        55 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3176 ordered_query1995
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 29 27 52
        115 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3178 ordered_query1861
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 27 29 47
        115 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3511 ordered_query1990
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 29 27 47
        55 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3513 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2073_1580 :
    rowColumnCheck integerGrams directData pair2073 1580 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair1580
    1580 pair_query1580.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1580
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair1580
      47 52 30 35 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2073.permutations pair_query1580.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair1580
        2073 1580 68 1 8 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1580
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 35 52
        49 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3179 ordered_query2397
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 35 30 52
        117 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3184 ordered_query2062
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 30 35 47
        117 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3514 ordered_query2392
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 35 30 47
        49 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3519 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2073_1719 :
    rowColumnCheck integerGrams directData pair2073 1719 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair1719
    1719 pair_query1719.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1719
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair1719
      47 52 34 36 0
      0 0 0 0
      pair_query2073.permutations pair_query1719.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair1719
        2073 1719 68 1 8 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1719
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 34 36 52
        53 3 7 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3183 ordered_query2464
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 36 34 52
        113 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3185 ordered_query2330
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 34 36 47
        113 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3518 ordered_query2459
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 36 34 47
        53 3 9 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3520 ordered_query2325
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2073_1818 :
    rowColumnCheck integerGrams directData pair2073 1818 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair1818
    1818 pair_query1818.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1818
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair1818
      47 52 37 42 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2073.permutations pair_query1818.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair1818
        2073 1818 68 1 8 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1818
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 42 52
        16 1 20 35 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3186 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 42 37 52
        84 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3191 ordered_query2531
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 37 42 47
        84 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3521 ordered_query2861
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 37 47
        16 1 25 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3526 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1030 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2073_1929 :
    rowColumnCheck integerGrams directData pair2073 1929 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair1929
    1929 pair_query1929.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1929
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair1929
      47 52 41 43 0
      0 0 0 0
      pair_query2073.permutations pair_query1929.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair1929
        2073 1929 68 1 8 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1929
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 43 52
        20 2 20 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query2933
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 41 52
        80 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3192 ordered_query2799
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 41 43 47
        80 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3525 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 43 41 47
        20 2 22 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3527 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2073_2073 :
    rowColumnCheck integerGrams directData pair2073 2073 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair2073
    2073 pair_query2073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair2073
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair2073
      47 52 47 52 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query2073.permutations pair_query2073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair2073
        2073 2073 68 1 8 8 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query2073
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 52 52
        0 0 47 52 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 47 52
        68 1 8 8 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 52 47
        68 1 18 18 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3531 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 47 47
        0 0 52 47 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3536 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3531 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_2073_2144 :
    rowColumnCheck integerGrams directData pair2073 2144 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair2144
    2144 pair_query2144.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair2144
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair2144
      47 52 51 53 0
      0 0 0 0
      pair_query2073.permutations pair_query2144.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair2144
        2073 2144 68 1 8 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query2144
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 53 52
        4 1 8 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 51 52
        64 1 8 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 53 47
        64 1 28 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3535 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 51 47
        4 1 28 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1138 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2073_2228 :
    rowColumnCheck integerGrams directData pair2073 2228 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair2228
    2228 pair_query2228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair2228
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair2228
      47 52 57 62 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2073.permutations pair_query2228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair2228
        2073 2228 68 1 8 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query2228
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 62 52
        1 1 20 35 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3206 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 62 57 52
        69 2 20 24 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3211 ordered_query3871
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 57 62 47
        69 2 21 25 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3541 ordered_query4201
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 57 47
        1 1 25 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3546 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1030 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2073_2259 :
    rowColumnCheck integerGrams directData pair2073 2259 = true := by
  apply row_decoded_column integerGrams directData pair2073 pair2259
    2259 pair_query2259.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair2259
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2073 pair2259
      47 52 61 63 0
      0 0 0 0
      pair_query2073.permutations pair_query2259.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2073 pair2259
        2073 2259 68 1 8 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2073 pair_query2259
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 63 52
        5 2 20 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3210 ordered_query4273
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 63 61 52
        65 2 20 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3212 ordered_query4139
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 61 63 47
        65 2 22 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3545 ordered_query4268
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 63 61 47
        5 2 22 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3547 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
