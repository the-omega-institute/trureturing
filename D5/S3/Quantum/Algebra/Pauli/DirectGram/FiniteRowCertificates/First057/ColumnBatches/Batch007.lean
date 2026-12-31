/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch007.coefficient_2229_0012
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2229_0012 :
    rowColumnCheck integerGrams directData pair2229 12 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair0012
    12 pair_query0012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0012
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair0012
      57 63 0 12 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query2229.permutations pair_query0012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair0012
        2229 12 64 1 9 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0012
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 12 63
        16 1 10 6 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query3819 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 0 63
        80 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3831 ordered_query0063
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 0 12 57
        80 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query4221 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 0 57
        16 1 16 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query4233 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0640 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_2229_0079 :
    rowColumnCheck integerGrams directData pair2229 79 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair0079
    79 pair_query0079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0079
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair0079
      57 63 1 13 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2229.permutations pair_query0079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair0079
        2229 79 64 1 9 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0079
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 13 63
        24 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3820 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 13 1 63
        88 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3832 ordered_query0130
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 1 13 57
        88 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4222 ordered_query0928
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 1 57
        24 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4234 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2229_0145 :
    rowColumnCheck integerGrams directData pair2229 145 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair0145
    145 pair_query0145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0145
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair0145
      57 63 2 14 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2229.permutations pair_query0145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair0145
        2229 145 64 1 9 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0145
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 14 63
        152 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query1001
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 14 2 63
        216 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3833 ordered_query0197
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 2 14 57
        216 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4223 ordered_query0995
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 14 2 57
        152 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4235 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2229_0210 :
    rowColumnCheck integerGrams directData pair2229 210 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair0210
    210 pair_query0210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0210
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair0210
      57 63 3 15 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2229.permutations pair_query0210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair0210
        2229 210 64 1 9 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0210
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 3 15 63
        144 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3822 ordered_query1068
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 15 3 63
        208 3 7 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3834 ordered_query0264
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 3 15 57
        208 3 11 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4224 ordered_query1062
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 15 3 57
        144 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4236 ordered_query0258
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2229_0266 :
    rowColumnCheck integerGrams directData pair2229 266 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair0266
    266 pair_query0266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0266
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair0266
      57 63 4 8 0
      0 0 0 0
      pair_query2229.permutations pair_query0266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair0266
        2229 266 64 1 9 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0266
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 8 63
        20 2 10 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3823 ordered_query0599
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 4 63
        84 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3827 ordered_query0331
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 4 8 57
        84 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4225 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 8 4 57
        20 2 19 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4229 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2229_0329 :
    rowColumnCheck integerGrams directData pair2229 329 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair0329
    329 pair_query0329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0329
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair0329
      57 63 5 9 0
      0 0 0 0
      pair_query2229.permutations pair_query0329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair0329
        2229 329 64 1 9 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0329
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 5 9 63
        28 3 7 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3824 ordered_query0666
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 9 5 63
        92 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3828 ordered_query0398
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 5 9 57
        92 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4226 ordered_query0660
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 9 5 57
        28 3 13 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4230 ordered_query0392
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2229_0391 :
    rowColumnCheck integerGrams directData pair2229 391 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair0391
    391 pair_query0391.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0391
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair0391
      57 63 6 10 0
      0 0 0 0
      pair_query2229.permutations pair_query0391.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair0391
        2229 391 64 1 9 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0391
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 6 10 63
        156 3 7 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3825 ordered_query0733
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 10 6 63
        220 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3829 ordered_query0465
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 6 10 57
        220 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4227 ordered_query0727
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 10 6 57
        156 3 13 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4231 ordered_query0459
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2229_0452 :
    rowColumnCheck integerGrams directData pair2229 452 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair0452
    452 pair_query0452.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0452
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair0452
      57 63 7 11 0
      0 0 0 0
      pair_query2229.permutations pair_query0452.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair0452
        2229 452 64 1 9 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0452
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 7 11 63
        148 3 7 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3826 ordered_query0800
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 11 7 63
        212 3 7 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3830 ordered_query0532
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 7 11 57
        212 3 13 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4228 ordered_query0794
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 11 7 57
        148 3 13 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4232 ordered_query0526
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2229_0958 :
    rowColumnCheck integerGrams directData pair2229 958 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair0958
    958 pair_query0958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0958
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair0958
      57 63 16 22 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2229.permutations pair_query0958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair0958
        2229 958 64 1 9 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0958
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 22 63
        18 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 22 16 63
        82 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3841 ordered_query1135
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 16 22 57
        82 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4237 ordered_query1531
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 16 57
        18 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4243 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2229_1151 :
    rowColumnCheck integerGrams directData pair2229 1151 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair1151
    1151 pair_query1151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1151
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair1151
      57 63 20 21 0
      0 0 0 0
      pair_query2229.permutations pair_query1151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair1151
        2229 1151 64 1 9 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1151
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 20 21 63
        22 3 7 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3839 ordered_query1470
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 21 20 63
        86 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3840 ordered_query1403
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 20 21 57
        86 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4241 ordered_query1464
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 21 20 57
        22 3 10 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4242 ordered_query1397
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2229_1294 :
    rowColumnCheck integerGrams directData pair2229 1294 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair1294
    1294 pair_query1294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1294
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair1294
      57 63 23 29 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2229.permutations pair_query1294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair1294
        2229 1294 64 1 9 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1294
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 29 63
        50 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query2006
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 29 23 63
        114 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3848 ordered_query1604
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 23 29 57
        114 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4244 ordered_query2000
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 29 23 57
        50 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4250 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2229_1459 :
    rowColumnCheck integerGrams directData pair2229 1459 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair1459
    1459 pair_query1459.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1459
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair1459
      57 63 27 28 0
      0 0 0 0
      pair_query2229.permutations pair_query1459.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair1459
        2229 1459 64 1 9 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1459
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 27 28 63
        54 3 7 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3846 ordered_query1939
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 28 27 63
        118 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3847 ordered_query1872
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 27 28 57
        118 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4248 ordered_query1933
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 28 27 57
        54 3 10 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4249 ordered_query1866
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2229_1581 :
    rowColumnCheck integerGrams directData pair2229 1581 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair1581
    1581 pair_query1581.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1581
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair1581
      57 63 30 36 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2229.permutations pair_query1581.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair1581
        2229 1581 64 1 9 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1581
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 36 63
        48 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query2475
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 36 30 63
        112 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3855 ordered_query2073
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 30 36 57
        112 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4251 ordered_query2469
        First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 36 30 57
        48 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4257 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2229_1718 :
    rowColumnCheck integerGrams directData pair2229 1718 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair1718
    1718 pair_query1718.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1718
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair1718
      57 63 34 35 0
      0 0 0 0
      pair_query2229.permutations pair_query1718.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair1718
        2229 1718 64 1 9 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1718
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 34 35 63
        52 3 7 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3853 ordered_query2408
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 35 34 63
        116 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3854 ordered_query2341
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 34 35 57
        116 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4255 ordered_query2402
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 35 34 57
        52 3 10 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4256 ordered_query2335
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2229_1819 :
    rowColumnCheck integerGrams directData pair2229 1819 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair1819
    1819 pair_query1819.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1819
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair1819
      57 63 37 43 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2229.permutations pair_query1819.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair1819
        2229 1819 64 1 9 7 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1819
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 43 63
        17 1 30 26 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3856 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 37 63
        81 2 24 20 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3862 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 43 57
        81 2 25 21 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4258 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 37 57
        17 1 36 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4264 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1460 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2229_1928 :
    rowColumnCheck integerGrams directData pair2229 1928 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair1928
    1928 pair_query1928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1928
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair1928
      57 63 41 42 0
      0 0 0 0
      pair_query2229.permutations pair_query1928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair1928
        2229 1928 64 1 9 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1928
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 42 63
        21 2 24 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query2877
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 41 63
        85 2 24 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3861 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 42 57
        85 2 27 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4262 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 42 41 57
        21 2 27 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4263 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2229_2074 :
    rowColumnCheck integerGrams directData pair2229 2074 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair2074
    2074 pair_query2074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair2074
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair2074
      57 63 47 53 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query2229.permutations pair_query2074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair2074
        2229 2074 64 1 9 8 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query2074
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 53 63
        1 1 30 26 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3866 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 47 63
        65 2 24 20 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query3872 ordered_query3212
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 47 53 57
        65 2 25 21 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4268 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0721 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 47 57
        1 1 36 20 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4274 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1460 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_2229_2143 :
    rowColumnCheck integerGrams directData pair2229 2143 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair2143
    2143 pair_query2143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair2143
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair2143
      57 63 51 52 0
      0 0 0 0
      pair_query2229.permutations pair_query2143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair2143
        2229 2143 64 1 9 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query2143
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 52 63
        5 2 24 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3870 ordered_query3547
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 51 63
        69 2 24 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query3480
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 51 52 57
        69 2 27 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4272 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 52 51 57
        5 2 27 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4273 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0777 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2229_2229 :
    rowColumnCheck integerGrams directData pair2229 2229 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair2229
    2229 pair_query2229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair2229
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair2229
      57 63 57 63 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query2229.permutations pair_query2229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair2229
        2229 2229 64 1 9 9 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query2229
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 63 63
        0 0 57 63 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3882 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 57 63
        64 1 9 9 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 63 57
        64 1 19 19 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query4278 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 57 57
        0 0 63 57 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query4284 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4278 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_2229_2258 :
    rowColumnCheck integerGrams directData pair2229 2258 = true := by
  apply row_decoded_column integerGrams directData pair2229 pair2258
    2258 pair_query2258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair2258
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2229 pair2258
      57 63 61 62 0
      0 0 0 0
      pair_query2229.permutations pair_query2258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2229 pair2258
        2229 2258 64 1 9 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2229 pair_query2258
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 62 63
        4 1 9 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 61 63
        68 1 9 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 62 57
        68 1 39 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4282 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 61 57
        4 1 39 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4283 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1579 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
