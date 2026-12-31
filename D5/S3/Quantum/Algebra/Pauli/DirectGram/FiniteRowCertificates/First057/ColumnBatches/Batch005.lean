/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch005.coefficient_2227_0004
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2227_0004 :
    rowColumnCheck integerGrams directData pair2227 4 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair0004
    4 pair_query0004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair0004
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair0004
      57 61 0 4 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query2227.permutations pair_query0004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair0004
        2227 4 4 1 9 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query0004
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 4 61
        16 1 10 4 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query3819 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 0 61
        20 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3823 ordered_query0061
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 0 4 57
        20 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query4087 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 0 57
        16 1 14 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query4091 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0560 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_2227_0071 :
    rowColumnCheck integerGrams directData pair2227 71 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair0071
    71 pair_query0071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair0071
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair0071
      57 61 1 5 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2227.permutations pair_query0071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair0071
        2227 71 4 1 9 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query0071
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 5 61
        24 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3820 ordered_query0396
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 5 1 61
        28 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3824 ordered_query0128
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 1 5 57
        28 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4088 ordered_query0392
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 5 1 57
        24 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4092 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2227_0137 :
    rowColumnCheck integerGrams directData pair2227 137 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair0137
    137 pair_query0137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair0137
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair0137
      57 61 2 6 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2227.permutations pair_query0137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair0137
        2227 137 4 1 9 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query0137
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 6 61
        152 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 6 2 61
        156 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3825 ordered_query0195
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 2 6 57
        156 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4089 ordered_query0459
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 2 57
        152 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4093 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2227_0202 :
    rowColumnCheck integerGrams directData pair2227 202 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair0202
    202 pair_query0202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair0202
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair0202
      57 61 3 7 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2227.permutations pair_query0202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair0202
        2227 202 4 1 9 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query0202
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 7 61
        144 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3822 ordered_query0530
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 7 3 61
        148 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3826 ordered_query0262
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 3 7 57
        148 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4090 ordered_query0526
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 7 3 57
        144 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4094 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2227_0512 :
    rowColumnCheck integerGrams directData pair2227 512 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair0512
    512 pair_query0512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair0512
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair0512
      57 61 8 12 0
      0 0 0 0
      pair_query2227.permutations pair_query0512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair0512
        2227 512 4 1 9 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query0512
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 12 61
        84 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3827 ordered_query0865
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 8 61
        80 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3831 ordered_query0597
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 8 12 57
        80 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4095 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 12 8 57
        84 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4099 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2227_0571 :
    rowColumnCheck integerGrams directData pair2227 571 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair0571
    571 pair_query0571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair0571
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair0571
      57 61 9 13 0
      0 0 0 0
      pair_query2227.permutations pair_query0571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair0571
        2227 571 4 1 9 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query0571
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 9 13 61
        92 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3828 ordered_query0932
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 13 9 61
        88 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3832 ordered_query0664
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 9 13 57
        88 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4096 ordered_query0928
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 13 9 57
        92 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4100 ordered_query0660
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2227_0629 :
    rowColumnCheck integerGrams directData pair2227 629 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair0629
    629 pair_query0629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair0629
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair0629
      57 61 10 14 0
      0 0 0 0
      pair_query2227.permutations pair_query0629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair0629
        2227 629 4 1 9 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query0629
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 10 14 61
        220 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3829 ordered_query0999
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 14 10 61
        216 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3833 ordered_query0731
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 10 14 57
        216 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4097 ordered_query0995
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 14 10 57
        220 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4101 ordered_query0727
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2227_0686 :
    rowColumnCheck integerGrams directData pair2227 686 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair0686
    686 pair_query0686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair0686
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair0686
      57 61 11 15 0
      0 0 0 0
      pair_query2227.permutations pair_query0686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair0686
        2227 686 4 1 9 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query0686
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 11 15 61
        212 3 7 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3830 ordered_query1066
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 15 11 61
        208 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3834 ordered_query0798
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 11 15 57
        208 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4098 ordered_query1062
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 15 11 57
        212 3 12 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4102 ordered_query0794
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0218 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2227_0956 :
    rowColumnCheck integerGrams directData pair2227 956 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair0956
    956 pair_query0956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair0956
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair0956
      57 61 16 20 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2227.permutations pair_query0956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair0956
        2227 956 4 1 9 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query0956
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 20 61
        18 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 20 16 61
        22 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3839 ordered_query1133
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 16 20 57
        22 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4103 ordered_query1397
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 16 57
        18 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4107 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2227_1198 :
    rowColumnCheck integerGrams directData pair2227 1198 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair1198
    1198 pair_query1198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair1198
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair1198
      57 61 21 22 0
      0 0 0 0
      pair_query2227.permutations pair_query1198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair1198
        2227 1198 4 1 9 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query1198
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 21 22 61
        86 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3840 ordered_query1535
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 22 21 61
        82 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3841 ordered_query1468
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 21 22 57
        82 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4108 ordered_query1531
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 22 21 57
        86 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4109 ordered_query1464
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2227_1292 :
    rowColumnCheck integerGrams directData pair2227 1292 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair1292
    1292 pair_query1292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair1292
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair1292
      57 61 23 27 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2227.permutations pair_query1292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair1292
        2227 1292 4 1 9 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query1292
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 27 61
        50 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query1870
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 27 23 61
        54 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3846 ordered_query1602
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 23 27 57
        54 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4110 ordered_query1866
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 27 23 57
        50 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4114 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2227_1499 :
    rowColumnCheck integerGrams directData pair2227 1499 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair1499
    1499 pair_query1499.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair1499
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair1499
      57 61 28 29 0
      0 0 0 0
      pair_query2227.permutations pair_query1499.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair1499
        2227 1499 4 1 9 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query1499
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 28 29 61
        118 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3847 ordered_query2004
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 29 28 61
        114 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3848 ordered_query1937
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 28 29 57
        114 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4115 ordered_query2000
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 29 28 57
        118 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4116 ordered_query1933
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2227_1579 :
    rowColumnCheck integerGrams directData pair2227 1579 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair1579
    1579 pair_query1579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair1579
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair1579
      57 61 30 34 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2227.permutations pair_query1579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair1579
        2227 1579 4 1 9 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query1579
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 34 61
        48 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query2339
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 34 30 61
        52 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3853 ordered_query2071
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 30 34 57
        52 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4117 ordered_query2335
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 34 30 57
        48 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4121 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2227_1751 :
    rowColumnCheck integerGrams directData pair2227 1751 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair1751
    1751 pair_query1751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair1751
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair1751
      57 61 35 36 0
      0 0 0 0
      pair_query2227.permutations pair_query1751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair1751
        2227 1751 4 1 9 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query1751
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 35 36 61
        116 3 7 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3854 ordered_query2473
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 36 35 61
        112 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3855 ordered_query2406
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 35 36 57
        112 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4122 ordered_query2469
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 36 35 57
        116 3 9 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4123 ordered_query2402
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2227_1817 :
    rowColumnCheck integerGrams directData pair2227 1817 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair1817
    1817 pair_query1817.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair1817
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair1817
      57 61 37 41 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2227.permutations pair_query1817.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair1817
        2227 1817 4 1 9 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query1817
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 41 61
        17 1 30 24 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3856 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 37 61
        21 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3860 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 41 57
        21 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4124 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 37 57
        17 1 34 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4128 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1380 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2227_1954 :
    rowColumnCheck integerGrams directData pair2227 1954 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair1954
    1954 pair_query1954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair1954
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair1954
      57 61 42 43 0
      0 0 0 0
      pair_query2227.permutations pair_query1954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair1954
        2227 1954 4 1 9 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query1954
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 43 61
        85 2 24 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 42 61
        81 2 24 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 43 57
        81 2 27 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4129 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 42 57
        85 2 26 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2227_2072 :
    rowColumnCheck integerGrams directData pair2227 2072 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair2072
    2072 pair_query2072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair2072
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair2072
      57 61 47 51 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2227.permutations pair_query2072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair2072
        2227 2072 4 1 9 8 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query2072
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 51 61
        1 1 30 24 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3866 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 47 61
        5 2 24 20 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3870 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 51 57
        5 2 25 21 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4134 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 47 57
        1 1 34 20 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4138 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1380 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2227_2159 :
    rowColumnCheck integerGrams directData pair2227 2159 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair2159
    2159 pair_query2159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair2159
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair2159
      57 61 52 53 0
      0 0 0 0
      pair_query2227.permutations pair_query2159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair2159
        2227 2159 4 1 9 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query2159
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 53 61
        69 2 24 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query3612
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0695 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 52 61
        65 2 24 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3872 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 53 57
        65 2 27 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4139 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 53 52 57
        69 2 26 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4140 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0749 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2227_2227 :
    rowColumnCheck integerGrams directData pair2227 2227 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair2227
    2227 pair_query2227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair2227
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair2227
      57 61 57 61 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query2227.permutations pair_query2227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair2227
        2227 2227 4 1 9 9 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query2227
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 61 61
        0 0 57 61 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3880 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 57 61
        4 1 9 9 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 61 57
        4 1 19 19 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 57 57
        0 0 61 57 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query4148 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4144 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_2227_2264 :
    rowColumnCheck integerGrams directData pair2227 2264 = true := by
  apply row_decoded_column integerGrams directData pair2227 pair2264
    2264 pair_query2264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2227 pair2264
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2227 pair2264
      57 61 62 63 0
      0 0 0 0
      pair_query2227.permutations pair_query2264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2227 pair2264
        2227 2264 4 1 9 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query2227 pair_query2264
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 63 61
        68 1 9 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 62 61
        64 1 9 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 63 57
        64 1 39 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 62 57
        68 1 29 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1179 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
