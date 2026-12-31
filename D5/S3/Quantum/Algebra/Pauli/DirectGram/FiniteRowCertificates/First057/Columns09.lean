/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/Columns09
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite coefficient_2226_0068 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/Columns09.coefficient_2226_0068
   digest: Exact coefficient_2226_0068 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2226_0068 :
    rowColumnCheck integerGrams directData pair2226 68 = true := by
  apply row_decoded_column integerGrams directData pair2226 pair0068
    68 pair_query0068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2226 pair0068
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2226 pair0068
      57 60 1 2 0
      0 0 0 0
      pair_query2226.permutations pair_query0068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2226 pair0068
        2226 68 128 1 9 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2226 pair_query0068
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 1 2 60
        24 2 10 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3820 ordered_query0194
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 1 60
        152 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 2 57
        152 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4021 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 2 1 57
        24 2 19 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4022 ordered_query0124
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2226_0265 :
    rowColumnCheck integerGrams directData pair2226 265 = true := by
  apply row_decoded_column integerGrams directData pair2226 pair0265
    265 pair_query0265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2226 pair0265
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2226 pair0265
      57 60 4 7 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2226.permutations pair_query0265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2226 pair0265
        2226 265 128 1 9 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2226 pair_query0265
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 7 60
        20 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3823 ordered_query0529
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 7 4 60
        148 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3826 ordered_query0328
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 4 7 57
        148 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4024 ordered_query0526
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 7 4 57
        20 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4027 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2226_0326 :
    rowColumnCheck integerGrams directData pair2226 326 = true := by
  apply row_decoded_column integerGrams directData pair2226 pair0326
    326 pair_query0326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2226 pair0326
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2226 pair0326
      57 60 5 6 0
      0 0 0 0
      pair_query2226.permutations pair_query0326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2226 pair0326
        2226 326 128 1 9 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2226 pair_query0326
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 5 6 60
        28 3 7 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3824 ordered_query0462
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 6 5 60
        156 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3825 ordered_query0395
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 5 6 57
        156 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4025 ordered_query0459
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 6 5 57
        28 3 10 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4026 ordered_query0392
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2226_0511 :
    rowColumnCheck integerGrams directData pair2226 511 = true := by
  apply row_decoded_column integerGrams directData pair2226 pair0511
    511 pair_query0511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2226 pair0511
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2226 pair0511
      57 60 8 11 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2226.permutations pair_query0511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2226 pair0511
        2226 511 128 1 9 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2226 pair_query0511
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 11 60
        84 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3827 ordered_query0797
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 11 8 60
        212 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3830 ordered_query0596
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 8 11 57
        212 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4028 ordered_query0794
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 11 8 57
        84 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4031 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2226_0568 :
    rowColumnCheck integerGrams directData pair2226 568 = true := by
  apply row_decoded_column integerGrams directData pair2226 pair0568
    568 pair_query0568.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2226 pair0568
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2226 pair0568
      57 60 9 10 0
      0 0 0 0
      pair_query2226.permutations pair_query0568.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2226 pair0568
        2226 568 128 1 9 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2226 pair_query0568
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 9 10 60
        92 3 7 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3828 ordered_query0730
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 10 9 60
        220 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3829 ordered_query0663
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 9 10 57
        220 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4029 ordered_query0727
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 10 9 57
        92 3 10 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4030 ordered_query0660
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2226_0741 :
    rowColumnCheck integerGrams directData pair2226 741 = true := by
  apply row_decoded_column integerGrams directData pair2226 pair0741
    741 pair_query0741.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2226 pair0741
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2226 pair0741
      57 60 12 15 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2226.permutations pair_query0741.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2226 pair0741
        2226 741 128 1 9 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2226 pair_query0741
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 15 60
        80 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3831 ordered_query1065
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 15 12 60
        208 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3834 ordered_query0864
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 12 15 57
        208 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4032 ordered_query1062
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 15 12 57
        80 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4035 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2226_0794 :
    rowColumnCheck integerGrams directData pair2226 794 = true := by
  apply row_decoded_column integerGrams directData pair2226 pair0794
    794 pair_query0794.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2226 pair0794
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2226 pair0794
      57 60 13 14 0
      0 0 0 0
      pair_query2226.permutations pair_query0794.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2226 pair0794
        2226 794 128 1 9 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2226 pair_query0794
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 13 14 60
        88 3 7 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3832 ordered_query0998
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 14 13 60
        216 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3833 ordered_query0931
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 13 14 57
        216 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4033 ordered_query0995
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 14 13 57
        88 3 10 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4034 ordered_query0928
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2226_0955 :
    rowColumnCheck integerGrams directData pair2226 955 = true := by
  apply row_decoded_column integerGrams directData pair2226 pair0955
    955 pair_query0955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2226 pair0955
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2226 pair0955
      57 60 16 19 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2226.permutations pair_query0955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2226 pair0955
        2226 955 128 1 9 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2226 pair_query0955
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 19 60
        18 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 19 16 60
        146 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3838 ordered_query1132
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 16 19 57
        146 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4036 ordered_query1330
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 16 57
        18 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4039 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2226_1004 :
    rowColumnCheck integerGrams directData pair2226 1004 = true := by
  apply row_decoded_column integerGrams directData pair2226 pair1004
    1004 pair_query1004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2226 pair1004
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2226 pair1004
      57 60 17 18 0
      0 0 0 0
      pair_query2226.permutations pair_query1004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2226 pair1004
        2226 1004 128 1 9 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2226 pair_query1004
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 17 18 60
        26 3 7 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3836 ordered_query1266
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 18 17 60
        154 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3837 ordered_query1199
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 17 18 57
        154 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4037 ordered_query1263
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 18 17 57
        26 3 10 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4038 ordered_query1196
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2226_1291 :
    rowColumnCheck integerGrams directData pair2226 1291 = true := by
  apply row_decoded_column integerGrams directData pair2226 pair1291
    1291 pair_query1291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2226 pair1291
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2226 pair1291
      57 60 23 26 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2226.permutations pair_query1291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2226 pair1291
        2226 1291 128 1 9 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2226 pair_query1291
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 23 26 60
        50 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3842 ordered_query1802
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 26 23 60
        178 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3845 ordered_query1601
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 23 26 57
        178 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4043 ordered_query1799
        First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 26 23 57
        50 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4046 ordered_query1598
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_2226_1333 :
    rowColumnCheck integerGrams directData pair2226 1333 = true := by
  apply row_decoded_column integerGrams directData pair2226 pair1333
    1333 pair_query1333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2226 pair1333
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2226 pair1333
      57 60 24 25 0
      0 0 0 0
      pair_query2226.permutations pair_query1333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2226 pair1333
        2226 1333 128 1 9 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query2226 pair_query1333
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 24 25 60
        58 3 7 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3843 ordered_query1735
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 25 24 60
        186 3 7 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3844 ordered_query1668
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 24 25 57
        186 3 10 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4044 ordered_query1732
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 25 24 57
        58 3 10 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4045 ordered_query1665
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_2226_1578 :
    rowColumnCheck integerGrams directData pair2226 1578 = true := by
  apply row_decoded_column integerGrams directData pair2226 pair1578
    1578 pair_query1578.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair2226 pair1578
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair2226 pair1578
      57 60 30 33 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query2226.permutations pair_query1578.permutations
      (row_hnum_of_cached_queries integerGrams directData pair2226 pair1578
        2226 1578 128 1 9 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query2226 pair_query1578
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 30 33 60
        48 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3849 ordered_query2271
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 33 30 60
        176 3 7 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query3852 ordered_query2070
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 30 33 57
        176 3 8 2 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4050 ordered_query2268
        First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 33 30 57
        48 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4053 ordered_query2067
        First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
