/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch005.coefficient_2072_0004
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2072_0004 :
    rowColumnCheck integerGrams directData pair2072 4 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair0004
    4 pair_query0004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0004
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair0004
      47 51 0 4 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query2072.permutations pair_query0004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair0004
        2072 4 4 1 8 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0004
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 4 51
        17 1 10 4 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query3149 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 0 51
        21 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3153 ordered_query0051
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 0 4 47
        21 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3417 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 0 47
        17 1 14 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query3421 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0560 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_2072_0071 :
    rowColumnCheck integerGrams directData pair2072 71 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair0071
    71 pair_query0071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0071
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair0071
      47 51 1 5 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2072.permutations pair_query0071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair0071
        2072 71 4 1 8 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0071
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 1 5 51
        25 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3150 ordered_query0386
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 5 1 51
        29 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3154 ordered_query0118
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 1 5 47
        29 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3418 ordered_query0382
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 5 1 47
        25 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3422 ordered_query0114
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2072_0137 :
    rowColumnCheck integerGrams directData pair2072 137 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair0137
    137 pair_query0137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0137
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair0137
      47 51 2 6 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2072.permutations pair_query0137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair0137
        2072 137 4 1 8 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0137
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 2 6 51
        153 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3151 ordered_query0453
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 6 2 51
        157 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3155 ordered_query0185
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 2 6 47
        157 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3419 ordered_query0449
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 6 2 47
        153 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3423 ordered_query0181
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2072_0202 :
    rowColumnCheck integerGrams directData pair2072 202 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair0202
    202 pair_query0202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0202
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair0202
      47 51 3 7 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2072.permutations pair_query0202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair0202
        2072 202 4 1 8 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0202
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 7 51
        145 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3152 ordered_query0520
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 7 3 51
        149 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3156 ordered_query0252
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 3 7 47
        149 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3420 ordered_query0516
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 7 3 47
        145 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3424 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2072_0512 :
    rowColumnCheck integerGrams directData pair2072 512 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair0512
    512 pair_query0512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0512
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair0512
      47 51 8 12 0
      0 0 0 0
      pair_query2072.permutations pair_query0512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair0512
        2072 512 4 1 8 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0512
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 8 12 51
        85 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3157 ordered_query0855
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 8 51
        81 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query0587
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 8 12 47
        81 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3425 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 12 8 47
        85 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3429 ordered_query0583
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2072_0571 :
    rowColumnCheck integerGrams directData pair2072 571 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair0571
    571 pair_query0571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0571
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair0571
      47 51 9 13 0
      0 0 0 0
      pair_query2072.permutations pair_query0571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair0571
        2072 571 4 1 8 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0571
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 9 13 51
        93 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3158 ordered_query0922
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 13 9 51
        89 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3162 ordered_query0654
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 9 13 47
        89 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3426 ordered_query0918
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 13 9 47
        93 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3430 ordered_query0650
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2072_0629 :
    rowColumnCheck integerGrams directData pair2072 629 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair0629
    629 pair_query0629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0629
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair0629
      47 51 10 14 0
      0 0 0 0
      pair_query2072.permutations pair_query0629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair0629
        2072 629 4 1 8 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0629
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 10 14 51
        221 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3159 ordered_query0989
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 14 10 51
        217 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3163 ordered_query0721
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 10 14 47
        217 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3427 ordered_query0985
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 14 10 47
        221 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3431 ordered_query0717
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2072_0686 :
    rowColumnCheck integerGrams directData pair2072 686 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair0686
    686 pair_query0686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0686
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair0686
      47 51 11 15 0
      0 0 0 0
      pair_query2072.permutations pair_query0686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair0686
        2072 686 4 1 8 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0686
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 11 15 51
        213 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3160 ordered_query1056
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 15 11 51
        209 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3164 ordered_query0788
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 11 15 47
        209 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3428 ordered_query1052
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 15 11 47
        213 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3432 ordered_query0784
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2072_0956 :
    rowColumnCheck integerGrams directData pair2072 956 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair0956
    956 pair_query0956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0956
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair0956
      47 51 16 20 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2072.permutations pair_query0956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair0956
        2072 956 4 1 8 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0956
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 20 51
        19 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query1391
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 20 16 51
        23 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3169 ordered_query1123
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 16 20 47
        23 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3433 ordered_query1387
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 20 16 47
        19 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3437 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2072_1198 :
    rowColumnCheck integerGrams directData pair2072 1198 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair1198
    1198 pair_query1198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1198
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair1198
      47 51 21 22 0
      0 0 0 0
      pair_query2072.permutations pair_query1198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair1198
        2072 1198 4 1 8 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1198
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 21 22 51
        87 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3170 ordered_query1525
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 22 21 51
        83 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3171 ordered_query1458
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 21 22 47
        83 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3438 ordered_query1521
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 22 21 47
        87 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3439 ordered_query1454
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2072_1292 :
    rowColumnCheck integerGrams directData pair2072 1292 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair1292
    1292 pair_query1292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1292
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair1292
      47 51 23 27 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2072.permutations pair_query1292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair1292
        2072 1292 4 1 8 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1292
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 23 27 51
        51 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3172 ordered_query1860
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 23 51
        55 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3176 ordered_query1592
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 23 27 47
        55 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3440 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 27 23 47
        51 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3444 ordered_query1588
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2072_1499 :
    rowColumnCheck integerGrams directData pair2072 1499 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair1499
    1499 pair_query1499.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1499
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair1499
      47 51 28 29 0
      0 0 0 0
      pair_query2072.permutations pair_query1499.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair1499
        2072 1499 4 1 8 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1499
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 28 29 51
        119 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3177 ordered_query1994
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 29 28 51
        115 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3178 ordered_query1927
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 28 29 47
        115 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3445 ordered_query1990
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 29 28 47
        119 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3446 ordered_query1923
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2072_1579 :
    rowColumnCheck integerGrams directData pair2072 1579 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair1579
    1579 pair_query1579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1579
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair1579
      47 51 30 34 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2072.permutations pair_query1579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair1579
        2072 1579 4 1 8 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1579
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 30 34 51
        49 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3179 ordered_query2329
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 34 30 51
        53 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3183 ordered_query2061
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 30 34 47
        53 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3447 ordered_query2325
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 34 30 47
        49 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3451 ordered_query2057
        First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2072_1751 :
    rowColumnCheck integerGrams directData pair2072 1751 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair1751
    1751 pair_query1751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1751
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair1751
      47 51 35 36 0
      0 0 0 0
      pair_query2072.permutations pair_query1751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair1751
        2072 1751 4 1 8 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1751
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 35 36 51
        117 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3184 ordered_query2463
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 36 35 51
        113 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3185 ordered_query2396
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 35 36 47
        113 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3452 ordered_query2459
        First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 36 35 47
        117 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3453 ordered_query2392
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2072_1817 :
    rowColumnCheck integerGrams directData pair2072 1817 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair1817
    1817 pair_query1817.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1817
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair1817
      47 51 37 41 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2072.permutations pair_query1817.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair1817
        2072 1817 4 1 8 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1817
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 41 51
        16 1 20 34 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3186 ordered_query2798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0834 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 37 51
        20 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3190 ordered_query2530
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 37 41 47
        20 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3454 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 41 37 47
        16 1 24 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3458 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0990 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2072_1954 :
    rowColumnCheck integerGrams directData pair2072 1954 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair1954
    1954 pair_query1954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1954
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair1954
      47 51 42 43 0
      0 0 0 0
      pair_query2072.permutations pair_query1954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair1954
        2072 1954 4 1 8 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1954
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 42 43 51
        84 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3191 ordered_query2932
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 42 51
        80 2 20 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3192 ordered_query2865
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 42 43 47
        80 2 23 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3459 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 43 42 47
        84 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3460 ordered_query2861
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2072_2072 :
    rowColumnCheck integerGrams directData pair2072 2072 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair2072
    2072 pair_query2072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair2072
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair2072
      47 51 47 51 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query2072.permutations pair_query2072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair2072
        2072 2072 4 1 8 8 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query2072
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 51 51
        0 0 47 51 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 47 51
        4 1 8 8 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 51 47
        4 1 18 18 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3464 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 47 47
        0 0 51 47 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3468 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3464 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_2072_2159 :
    rowColumnCheck integerGrams directData pair2072 2159 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair2159
    2159 pair_query2159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair2159
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair2159
      47 51 52 53 0
      0 0 0 0
      pair_query2072.permutations pair_query2159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair2159
        2072 2159 4 1 8 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query2159
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 53 51
        68 1 8 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 52 51
        64 1 8 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 53 47
        64 1 38 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3469 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 52 47
        68 1 28 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3470 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1138 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2072_2227 :
    rowColumnCheck integerGrams directData pair2072 2227 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair2227
    2227 pair_query2227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair2227
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair2227
      47 51 57 61 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2072.permutations pair_query2227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair2227
        2072 2227 4 1 8 9 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query2227
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 61 51
        1 1 20 34 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3206 ordered_query4138
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0834 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 57 51
        5 2 20 24 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3210 ordered_query3870
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 57 61 47
        5 2 21 25 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3474 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 61 57 47
        1 1 24 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3478 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0990 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2072_2264 :
    rowColumnCheck integerGrams directData pair2072 2264 = true := by
  apply row_decoded_column integerGrams directData pair2072 pair2264
    2264 pair_query2264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair2264
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2072 pair2264
      47 51 62 63 0
      0 0 0 0
      pair_query2072.permutations pair_query2264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2072 pair2264
        2072 2264 4 1 8 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2072 pair_query2264
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 62 63 51
        69 2 20 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3211 ordered_query4272
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 63 62 51
        65 2 20 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3212 ordered_query4205
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 62 63 47
        65 2 23 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3479 ordered_query4268
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 63 62 47
        69 2 22 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3480 ordered_query4201
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
