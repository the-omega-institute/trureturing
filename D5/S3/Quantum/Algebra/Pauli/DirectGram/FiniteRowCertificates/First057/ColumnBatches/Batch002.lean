/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First057/ColumnBatches/Batch002.coefficient_2229_0145
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2229_0145 :
    rowColumnCheck integerGrams directData pair2229 145 = true :=
  row_decoded_column integerGrams directData pair2229 pair0145 145 pair_query0145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0145 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229
    pair0145 57 63 2 14 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2229.permutations pair_query0145.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2229 pair0145 2229 145 64 1 9 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0145 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 2 14 63 152 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3821 ordered_query1001 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 14
    2 63 216 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3833 ordered_query0197 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 2 14 57 216 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4223
    ordered_query0995 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 14 2 57 152 2 13 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4235 ordered_query0191 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_2229_0210 :
    rowColumnCheck integerGrams directData pair2229 210 = true :=
  row_decoded_column integerGrams directData pair2229 pair0210 210 pair_query0210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0210 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229
    pair0210 57 63 3 15 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2229.permutations pair_query0210.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2229 pair0210 2229 210 64 1 9 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0210 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 3 15 63 144 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3822 ordered_query1068 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 15
    3 63 208 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3834 ordered_query0264 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 3 15 57 208 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query4224
    ordered_query1062 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 15 3 57 144 2 13 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4236 ordered_query0258 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_2229_0266 :
    rowColumnCheck integerGrams directData pair2229 266 = true :=
  row_decoded_column integerGrams directData pair2229 pair0266 266 pair_query0266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0266 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229 pair0266 57 63 4 8 0 0 0 0 0 pair_query2229.permutations pair_query0266.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2229 pair0266 2229 266 64 1 9 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0266 holo_map064 holo_dim1 holo_nums1 entry_holo1_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    4 8 63 20 2 10 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3823 ordered_query0599 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 8 4 63 84 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3827 ordered_query0331 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 4 8 57 84 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4225 ordered_query0593
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 8 4 57 20 2 19 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4229 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) )) scalar065_10)

theorem coefficient_2229_0329 :
    rowColumnCheck integerGrams directData pair2229 329 = true :=
  row_decoded_column integerGrams directData pair2229 pair0329 329 pair_query0329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0329 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229 pair0329 57 63 5 9 0 0 0 0 0 pair_query2229.permutations pair_query0329.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2229 pair0329 2229 329 64 1 9 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0329 holo_map064 holo_dim1 holo_nums1 entry_holo1_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    5 9 63 28 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3824 ordered_query0666 mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 9 5 63 92 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3828 ordered_query0398 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 63 5 9 57 92 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4226 ordered_query0660 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 9 5 57 28 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4230 ordered_query0392 mixed_map028 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2229_0391 :
    rowColumnCheck integerGrams directData pair2229 391 = true :=
  row_decoded_column integerGrams directData pair2229 pair0391 391 pair_query0391.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0391 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229 pair0391 57 63 6 10 0 0 0 0 0 pair_query2229.permutations pair_query0391.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2229 pair0391 2229 391 64 1 9 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0391 holo_map064 holo_dim1 holo_nums1 entry_holo1_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    6 10 63 156 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3825 ordered_query0733 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 10 6 63 220 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3829 ordered_query0465 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 6 10 57 220 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4227 ordered_query0727 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 10 6 57 156 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4231 ordered_query0459 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2229_0452 :
    rowColumnCheck integerGrams directData pair2229 452 = true :=
  row_decoded_column integerGrams directData pair2229 pair0452 452 pair_query0452.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0452 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229 pair0452 57 63 7 11 0 0 0 0 0 pair_query2229.permutations pair_query0452.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2229 pair0452 2229 452 64 1 9 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0452 holo_map064 holo_dim1 holo_nums1 entry_holo1_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    7 11 63 148 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3826 ordered_query0800 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 11 7 63 212 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3830 ordered_query0532 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 7 11 57 212 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4228 ordered_query0794 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 11 7 57 148 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4232 ordered_query0526 mixed_map148
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2229_0958 :
    rowColumnCheck integerGrams directData pair2229 958 = true :=
  row_decoded_column integerGrams directData pair2229 pair0958 958 pair_query0958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair0958 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229
    pair0958 57 63 16 22 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2229.permutations pair_query0958.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2229 pair0958 2229 958 64 1 9 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2229 pair_query0958 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 16 22 63 18 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3835 ordered_query1537 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 22
    16 63 82 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3841 ordered_query1135 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 16 22 57 82 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4237 ordered_query1531 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 22
    16 57 18 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4243 ordered_query1129 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_2229_1151 :
    rowColumnCheck integerGrams directData pair2229 1151 = true :=
  row_decoded_column integerGrams directData pair2229 pair1151 1151 pair_query1151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1151 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229 pair1151 57 63 20 21 0 0 0 0 0 pair_query2229.permutations pair_query1151.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2229 pair1151 2229 1151 64 1 9 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1151 holo_map064 holo_dim1 holo_nums1 entry_holo1_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 20 21 63 22 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3839 ordered_query1470 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 21 20 63 86 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3840 ordered_query1403 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 20 21 57 86 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4241 ordered_query1464
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 21 20 57 22 3 10 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4242 ordered_query1397 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_2229_1294 :
    rowColumnCheck integerGrams directData pair2229 1294 = true :=
  row_decoded_column integerGrams directData pair2229 pair1294 1294 pair_query1294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1294 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229
    pair1294 57 63 23 29 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2229.permutations pair_query1294.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2229 pair1294 2229 1294 64 1 9 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1294 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 23 29 63 50 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3842 ordered_query2006 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 29
    23 63 114 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3848 ordered_query1604 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 23 29 57 114 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4244 ordered_query2000 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 29
    23 57 50 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4250 ordered_query1598 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_2229_1459 :
    rowColumnCheck integerGrams directData pair2229 1459 = true :=
  row_decoded_column integerGrams directData pair2229 pair1459 1459 pair_query1459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1459 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229 pair1459 57 63 27 28 0 0 0 0 0 pair_query2229.permutations pair_query1459.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2229 pair1459 2229 1459 64 1 9 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1459 holo_map064 holo_dim1 holo_nums1 entry_holo1_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 27 28 63 54 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3846 ordered_query1939 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 28 27 63 118 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3847 ordered_query1872 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 27 28 57 118 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4248 ordered_query1933
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 28 27 57 54 3 10 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4249 ordered_query1866 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_2229_1581 :
    rowColumnCheck integerGrams directData pair2229 1581 = true :=
  row_decoded_column integerGrams directData pair2229 pair1581 1581 pair_query1581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1581 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229
    pair1581 57 63 30 36 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2229.permutations pair_query1581.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2229 pair1581 2229 1581 64 1 9 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1581 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 30 36 63 48 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3849 ordered_query2475 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 36
    30 63 112 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3855 ordered_query2073 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 30 36 57 112 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4251 ordered_query2469 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 36
    30 57 48 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4257 ordered_query2067 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_2229_1718 :
    rowColumnCheck integerGrams directData pair2229 1718 = true :=
  row_decoded_column integerGrams directData pair2229 pair1718 1718 pair_query1718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1718 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229 pair1718 57 63 34 35 0 0 0 0 0 pair_query2229.permutations pair_query1718.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2229 pair1718 2229 1718 64 1 9 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1718 holo_map064 holo_dim1 holo_nums1 entry_holo1_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 34 35 63 52 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3853 ordered_query2408 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 35 34 63 116 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3854 ordered_query2341 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 34 35 57 116 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4255 ordered_query2402
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 35 34 57 52 3 10 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4256 ordered_query2335 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_2229_1819 :
    rowColumnCheck integerGrams directData pair2229 1819 = true :=
  row_decoded_column integerGrams directData pair2229 pair1819 1819 pair_query1819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1819 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2229 pair1819 57 63 37 43 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2229.permutations
    pair_query1819.permutations (row_hnum_of_cached_queries integerGrams directData pair2229 pair1819 2229 1819 64 1 9 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2229
    pair_query1819 holo_map064 holo_dim1 holo_nums1 entry_holo1_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 43 63 17 1 30 26 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3856 ordered_query2944 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1226 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 43 37 63 81 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3862 ordered_query2542 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 37 43 57 81 2 25 21 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4258 ordered_query2938 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 63 43 37 57 17 1 36 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4264 ordered_query2536
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1460 (by decide +kernel) )) scalar057_01)

theorem coefficient_2229_1928 :
    rowColumnCheck integerGrams directData pair2229 1928 = true :=
  row_decoded_column integerGrams directData pair2229 pair1928 1928 pair_query1928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair1928 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229 pair1928 57 63 41 42 0 0 0 0 0 pair_query2229.permutations pair_query1928.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2229 pair1928 2229 1928 64 1 9 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2229 pair_query1928 holo_map064 holo_dim1 holo_nums1 entry_holo1_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 41 42 63 21 2 24 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3860 ordered_query2877 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 42 41 63 85 2 24 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3861 ordered_query2810 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 41 42 57 85 2 27 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4262 ordered_query2871 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 42 41 57 21 2 27 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4263 ordered_query2804
    mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) )) scalar065_10)

theorem coefficient_2229_2074 :
    rowColumnCheck integerGrams directData pair2229 2074 = true :=
  row_decoded_column integerGrams directData pair2229 pair2074 2074 pair_query2074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair2074 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2229 pair2074 57 63 47 53 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2229.permutations
    pair_query2074.permutations (row_hnum_of_cached_queries integerGrams directData pair2229 pair2074 2229 2074 64 1 9 8 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2229
    pair_query2074 holo_map064 holo_dim1 holo_nums1 entry_holo1_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 53 63 1 1 30 26 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query3866 ordered_query3614 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1226 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 53 47 63 65 2 24 20 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3872 ordered_query3212 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 47 53 57 65 2 25 21 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query4268 ordered_query3608 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    53 47 57 1 1 36 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4274 ordered_query3206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1460 (by decide +kernel) )) scalar057_01)

theorem coefficient_2229_2143 :
    rowColumnCheck integerGrams directData pair2229 2143 = true :=
  row_decoded_column integerGrams directData pair2229 pair2143 2143 pair_query2143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair2143 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229 pair2143 57 63 51 52 0 0 0 0 0 pair_query2229.permutations pair_query2143.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2229 pair2143 2229 2143 64 1 9 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2229 pair_query2143 holo_map064 holo_dim1 holo_nums1 entry_holo1_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 51 52 63 5 2 24 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3870 ordered_query3547 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 52 51 63 69 2 24 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3871 ordered_query3480 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 51 52 57 69 2 27 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4272 ordered_query3541 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 52 51 57 5 2 27 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4273 ordered_query3474 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) )) scalar065_10)

theorem coefficient_2229_2229 :
    rowColumnCheck integerGrams directData pair2229 2229 = true :=
  row_decoded_column integerGrams directData pair2229 pair2229 2229 pair_query2229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair2229 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2229 pair2229 57 63 57 63 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query2229.permutations
    pair_query2229.permutations (row_hnum_of_cached_queries integerGrams directData pair2229 pair2229 2229 2229 64 1 9 9 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query2229
    pair_query2229 holo_map064 holo_dim1 holo_nums1 entry_holo1_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 57 63 63 0 0 57 63 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query3876 ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3882 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 63 57 63 64 1 9 9 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query3882 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 63 57 64 1 19 19 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query4278 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0779 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    63 57 57 0 0 63 57 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query4284 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_4278 (by decide +kernel) )) scalar057_06)

theorem coefficient_2229_2258 :
    rowColumnCheck integerGrams directData pair2229 2258 = true :=
  row_decoded_column integerGrams directData pair2229 pair2258 2258 pair_query2258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2229 pair2258 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2229 pair2258 57 63 61 62 0 0 0 0 0 pair_query2229.permutations pair_query2258.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2229 pair2258 2229 2258 64 1 9 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2229 pair_query2258 holo_map064 holo_dim1 holo_nums1 entry_holo1_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 61 62 63 4 1 9 29 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3880 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0389 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 62 61 63 68 1 9 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3881 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 62 57 68 1 39 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4282 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 61 57 4 1 39 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4283 ordered_query4144 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1579 (by decide +kernel) )) scalar065_10)

theorem coefficient_2230_0016 :
    rowColumnCheck integerGrams directData pair2230 16 = true :=
  row_decoded_column integerGrams directData pair2230 pair0016 16 pair_query0016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair0016 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2230 pair0016 57 64 0 16 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query2230.permutations
    pair_query0016.permutations (row_hnum_of_cached_queries integerGrams directData pair2230 pair0016 2230 16 2 1 9 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query2230
    pair_query0016 holo_map002 holo_dim1 holo_nums1 entry_holo1_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 16 64 16 1 10 7 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query3819 ordered_query1136 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0407 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 16 0 64 18 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3835 ordered_query0064 First066Data.first066_mixed_map018
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 0 16 57 18 2 17 1 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query4288 ordered_query1129 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 16 0 57 16 1 17 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query4304 ordered_query0057
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0680 (by decide +kernel) )) scalar057_05)

theorem coefficient_2230_0083 :
    rowColumnCheck integerGrams directData pair2230 83 = true :=
  row_decoded_column integerGrams directData pair2230 pair0083 83 pair_query0083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair0083 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230
    pair0083 57 64 1 17 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2230.permutations pair_query0083.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2230 pair0083 2230 83 2 1 9 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2230 pair_query0083 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 1 17 64 24 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3820 ordered_query1203 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 17
    1 64 26 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3836 ordered_query0131 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 1 17 57 26 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4289 ordered_query1196 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 17
    1 57 24 2 14 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4305 ordered_query0124 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2230_0149 :
    rowColumnCheck integerGrams directData pair2230 149 = true :=
  row_decoded_column integerGrams directData pair2230 pair0149 149 pair_query0149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair0149 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230
    pair0149 57 64 2 18 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2230.permutations pair_query0149.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2230 pair0149 2230 149 2 1 9 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2230 pair_query0149 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 2 18 64 152 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3821 ordered_query1270 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 18
    2 64 154 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3837 ordered_query0198 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 2 18 57 154 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4290 ordered_query1263 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 18
    2 57 152 2 14 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4306 ordered_query0191 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2230_0214 :
    rowColumnCheck integerGrams directData pair2230 214 = true :=
  row_decoded_column integerGrams directData pair2230 pair0214 214 pair_query0214.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair0214 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230
    pair0214 57 64 3 19 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2230.permutations pair_query0214.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2230 pair0214 2230 214 2 1 9 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2230 pair_query0214 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 3 19 64 144 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3822 ordered_query1337 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 19
    3 64 146 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3838 ordered_query0265 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 3 19 57 146 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4291 ordered_query1330 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 19
    3 57 144 2 14 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4307 ordered_query0258 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2230_0278 :
    rowColumnCheck integerGrams directData pair2230 278 = true :=
  row_decoded_column integerGrams directData pair2230 pair0278 278 pair_query0278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair0278 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230
    pair0278 57 64 4 20 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2230.permutations pair_query0278.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2230 pair0278 2230 278 2 1 9 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2230 pair_query0278 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 20 64 20 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3823 ordered_query1404 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 20
    4 64 22 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3839 ordered_query0332 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 4 20 57 22 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4292 ordered_query1397 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 20
    4 57 20 2 14 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4308 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2230_0521 :
    rowColumnCheck integerGrams directData pair2230 521 = true :=
  row_decoded_column integerGrams directData pair2230 pair0521 521 pair_query0521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair0521 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230
    pair0521 57 64 8 21 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2230.permutations pair_query0521.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2230 pair0521 2230 521 2 1 9 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2230 pair_query0521 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 8 21 64 84 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3827 ordered_query1471 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 21
    8 64 86 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3840 ordered_query0600 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 8 21 57 86 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4296 ordered_query1464 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 21
    8 57 84 2 14 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4309 ordered_query0593 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2230_0748 :
    rowColumnCheck integerGrams directData pair2230 748 = true :=
  row_decoded_column integerGrams directData pair2230 pair0748 748 pair_query0748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair0748 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230
    pair0748 57 64 12 22 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2230.permutations pair_query0748.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2230 pair0748 2230 748 2 1 9 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2230 pair_query0748 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 12 22 64 80 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3831 ordered_query1538 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 22
    12 64 82 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3841 ordered_query0868 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 12 22 57 82 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4300 ordered_query1531 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 22
    12 57 80 2 14 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4310 ordered_query0861 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2230_1295 :
    rowColumnCheck integerGrams directData pair2230 1295 = true :=
  row_decoded_column integerGrams directData pair2230 pair1295 1295 pair_query1295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair1295 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230 pair1295 57 64 23 30 0 0 0 0 0 pair_query2230.permutations pair_query1295.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2230 pair1295 2230 1295 2 1 9 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2230 pair_query1295 holo_map002 holo_dim1 holo_nums1 entry_holo1_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 23
    30 64 50 2 10 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3842 ordered_query2074 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 30 23 64 48 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3849 ordered_query1605 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 23 30 57 48 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4311 ordered_query2067
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 30 23 57 50 2 18 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4318 ordered_query1598 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) )) scalar065_10)

theorem coefficient_2230_1339 :
    rowColumnCheck integerGrams directData pair2230 1339 = true :=
  row_decoded_column integerGrams directData pair2230 pair1339 1339 pair_query1339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair1339 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230 pair1339 57 64 24 31 0 0 0 0 0 pair_query2230.permutations pair_query1339.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2230 pair1339 2230 1339 2 1 9 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2230 pair_query1339 holo_map002 holo_dim1 holo_nums1 entry_holo1_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 24
    31 64 58 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3843 ordered_query2141 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 31 24 64 56 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3850 ordered_query1672 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 24 31 57 56 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4312 ordered_query2134
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 31 24 57 58 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4319 ordered_query1665 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2230_1382 :
    rowColumnCheck integerGrams directData pair2230 1382 = true :=
  row_decoded_column integerGrams directData pair2230 pair1382 1382 pair_query1382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair1382 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230 pair1382 57 64 25 32 0 0 0 0 0 pair_query2230.permutations pair_query1382.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2230 pair1382 2230 1382 2 1 9 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2230 pair_query1382 holo_map002 holo_dim1 holo_nums1 entry_holo1_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 25
    32 64 186 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3844 ordered_query2208 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 32 25 64 184 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3851 ordered_query1739 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 25 32 57 184 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4313 ordered_query2201
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 32 25 57 186 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4320 ordered_query1732 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2230_1424 :
    rowColumnCheck integerGrams directData pair2230 1424 = true :=
  row_decoded_column integerGrams directData pair2230 pair1424 1424 pair_query1424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair1424 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230 pair1424 57 64 26 33 0 0 0 0 0 pair_query2230.permutations pair_query1424.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2230 pair1424 2230 1424 2 1 9 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2230 pair_query1424 holo_map002 holo_dim1 holo_nums1 entry_holo1_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 26
    33 64 178 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3845 ordered_query2275 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 33 26 64 176 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3852 ordered_query1806 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 26 33 57 176 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4314 ordered_query2268
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 33 26 57 178 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4321 ordered_query1799 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2230_1465 :
    rowColumnCheck integerGrams directData pair2230 1465 = true :=
  row_decoded_column integerGrams directData pair2230 pair1465 1465 pair_query1465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair1465 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230 pair1465 57 64 27 34 0 0 0 0 0 pair_query2230.permutations pair_query1465.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2230 pair1465 2230 1465 2 1 9 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2230 pair_query1465 holo_map002 holo_dim1 holo_nums1 entry_holo1_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 27
    34 64 54 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3846 ordered_query2342 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 34 27 64 52 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3853 ordered_query1873 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 27 34 57 52 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4315 ordered_query2335
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 34 27 57 54 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4322 ordered_query1866 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2230_1505 :
    rowColumnCheck integerGrams directData pair2230 1505 = true :=
  row_decoded_column integerGrams directData pair2230 pair1505 1505 pair_query1505.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair1505 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230 pair1505 57 64 28 35 0 0 0 0 0 pair_query2230.permutations pair_query1505.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2230 pair1505 2230 1505 2 1 9 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2230 pair_query1505 holo_map002 holo_dim1 holo_nums1 entry_holo1_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 28
    35 64 118 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3847 ordered_query2409 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 35 28 64 116 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3854 ordered_query1940 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 28 35 57 116 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4316 ordered_query2402
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 35 28 57 118 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4323 ordered_query1933 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2230_1544 :
    rowColumnCheck integerGrams directData pair2230 1544 = true :=
  row_decoded_column integerGrams directData pair2230 pair1544 1544 pair_query1544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair1544 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230 pair1544 57 64 29 36 0 0 0 0 0 pair_query2230.permutations pair_query1544.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2230 pair1544 2230 1544 2 1 9 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2230 pair_query1544 holo_map002 holo_dim1 holo_nums1 entry_holo1_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 29
    36 64 114 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3848 ordered_query2476 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 36 29 64 112 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3855 ordered_query2007 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 29 36 57 112 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4317 ordered_query2469
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 36 29 57 114 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query4324 ordered_query2000 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2230_1820 :
    rowColumnCheck integerGrams directData pair2230 1820 = true :=
  row_decoded_column integerGrams directData pair2230 pair1820 1820 pair_query1820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair1820 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2230 pair1820 57 64 37 44 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2230.permutations
    pair_query1820.permutations (row_hnum_of_cached_queries integerGrams directData pair2230 pair1820 2230 1820 2 1 9 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2230
    pair_query1820 holo_map002 holo_dim1 holo_nums1 entry_holo1_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 44 64 17 1 30 27 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3856 ordered_query3012 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1227 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 44 37 64 19 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3863 ordered_query2543
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 37 44 57 19 2 25 21 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4325 ordered_query3005 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 44 37 57 17 1 37 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query4332 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1500 (by decide +kernel) )) scalar057_01)

theorem coefficient_2230_2026 :
    rowColumnCheck integerGrams directData pair2230 2026 = true :=
  row_decoded_column integerGrams directData pair2230 pair2026 2026 pair_query2026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair2026 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230 pair2026 57 64 45 46 0 0 0 0 0 pair_query2230.permutations pair_query2026.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2230 pair2026 2230 2026 2 1 9 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2230 pair_query2026 holo_map002 holo_dim1 holo_nums1 entry_holo1_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 45
    46 64 51 2 24 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3864 ordered_query3146 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 46 45 64 49 2 24 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3865 ordered_query3079 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 45 46 57 49 2 27 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4333 ordered_query3139
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 46 45 57 51 2 26 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4334 ordered_query3072 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_2230_2075 :
    rowColumnCheck integerGrams directData pair2230 2075 = true :=
  row_decoded_column integerGrams directData pair2230 pair2075 2075 pair_query2075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair2075 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2230 pair2075 57 64 47 54 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2230.permutations
    pair_query2075.permutations (row_hnum_of_cached_queries integerGrams directData pair2230 pair2075 2230 2075 2 1 9 8 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2230
    pair_query2075 holo_map002 holo_dim1 holo_nums1 entry_holo1_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 54 64 1 1 30 27 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query3866 ordered_query3682 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1227 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 54 47 64 3 2 24 20 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3873 ordered_query3213 First066Data.first066_mixed_map003
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 47 54 57 3 2 25 21 28 1 1 (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4335 ordered_query3675 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 54 47 57 1 1 37 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4342 ordered_query3206
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1500 (by decide +kernel) )) scalar057_01)

theorem coefficient_2230_2201 :
    rowColumnCheck integerGrams directData pair2230 2201 = true :=
  row_decoded_column integerGrams directData pair2230 pair2201 2201 pair_query2201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair2201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230 pair2201 57 64 55 56 0 0 0 0 0 pair_query2230.permutations pair_query2201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2230 pair2201 2230 2201 2 1 9 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2230 pair_query2201 holo_map002 holo_dim1 holo_nums1 entry_holo1_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 55
    56 64 35 2 24 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3874 ordered_query3816 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 56 55 64 33 2 24 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3875 ordered_query3749 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 55 56 57 33 2 27 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4343 ordered_query3809
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 56 55 57 35 2 26 21 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query4344 ordered_query3742 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_2230_2230 :
    rowColumnCheck integerGrams directData pair2230 2230 = true :=
  row_decoded_column integerGrams directData pair2230 pair2230 2230 pair_query2230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair2230 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2230 pair2230 57 64 57 64 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query2230.permutations
    pair_query2230.permutations (row_hnum_of_cached_queries integerGrams directData pair2230 pair2230 2230 2230 2 1 9 9 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query2230
    pair_query2230 holo_map002 holo_dim1 holo_nums1 entry_holo1_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 57 64 64 0 0 57 64 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query3876 ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3883 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 64 57 64 2 1 9 9 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query3883 ordered_query3883 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 57 64 57 2 1 19 19 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query4345 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0779 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 64 64 57 57 0 0 64 57 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query4352 ordered_query3876
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4345 (by decide +kernel) )) scalar057_06)

theorem coefficient_2230_2276 :
    rowColumnCheck integerGrams directData pair2230 2276 = true :=
  row_decoded_column integerGrams directData pair2230 pair2276 2276 pair_query2276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2230 pair2276 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2230 pair2276 57 64 65 66 0 0 0 0 0 pair_query2230.permutations pair_query2276.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2230 pair2276 2230 2276 2 1 9 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2230 pair_query2276 holo_map002 holo_dim1 holo_nums1 entry_holo1_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 65
    66 64 34 1 9 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3884 ordered_query4486 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 66 65 64 32 1 9 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3885 ordered_query4419 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 65 66 57 32 1 39 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4353 ordered_query4479
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 66 65 57 34 1 29 19 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4354 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1179 (by decide +kernel) )) scalar065_10)

theorem coefficient_2231_0023 :
    rowColumnCheck integerGrams directData pair2231 23 = true :=
  row_decoded_column integerGrams directData pair2231 pair0023 23 pair_query0023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0023 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2231 pair0023 57 65 0 23 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query2231.permutations
    pair_query0023.permutations (row_hnum_of_cached_queries integerGrams directData pair2231 pair0023 2231 23 34 1 9 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query2231
    pair_query0023 holo_map034 holo_dim1 holo_nums1 entry_holo1_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 23 65 16 1 10 8 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query3819 ordered_query1606 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0408 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 23 0 65 50 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3842 ordered_query0065 First066Data.first066_mixed_map050
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 0 23 57 50 2 17 1 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query4355 ordered_query1598 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 23 0 57 16 1 18 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query4378 ordered_query0057
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0720 (by decide +kernel) )) scalar057_05)

theorem coefficient_2231_0090 :
    rowColumnCheck integerGrams directData pair2231 90 = true :=
  row_decoded_column integerGrams directData pair2231 pair0090 90 pair_query0090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0090 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231
    pair0090 57 65 1 24 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2231.permutations pair_query0090.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2231 pair0090 2231 90 34 1 9 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0090 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 1 24 65 24 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3820 ordered_query1673 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 24
    1 65 58 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3843 ordered_query0132 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 1 24 57 58 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4356 ordered_query1665 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 24
    1 57 24 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4379 ordered_query0124 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2231_0156 :
    rowColumnCheck integerGrams directData pair2231 156 = true :=
  row_decoded_column integerGrams directData pair2231 pair0156 156 pair_query0156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0156 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231
    pair0156 57 65 2 25 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2231.permutations pair_query0156.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2231 pair0156 2231 156 34 1 9 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0156 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 2 25 65 152 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3821 ordered_query1740 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 25
    2 65 186 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3844 ordered_query0199 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 2 25 57 186 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4357 ordered_query1732 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 25
    2 57 152 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4380 ordered_query0191 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2231_0221 :
    rowColumnCheck integerGrams directData pair2231 221 = true :=
  row_decoded_column integerGrams directData pair2231 pair0221 221 pair_query0221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0221 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231
    pair0221 57 65 3 26 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2231.permutations pair_query0221.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2231 pair0221 2231 221 34 1 9 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0221 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 3 26 65 144 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3822 ordered_query1807 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 26
    3 65 178 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3845 ordered_query0266 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 3 26 57 178 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4358 ordered_query1799 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 26
    3 57 144 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4381 ordered_query0258 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2231_0285 :
    rowColumnCheck integerGrams directData pair2231 285 = true :=
  row_decoded_column integerGrams directData pair2231 pair0285 285 pair_query0285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0285 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231
    pair0285 57 65 4 27 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2231.permutations pair_query0285.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2231 pair0285 2231 285 34 1 9 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0285 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 27 65 20 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3823 ordered_query1874 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 27
    4 65 54 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3846 ordered_query0333 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 4 27 57 54 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4359 ordered_query1866 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 27
    4 57 20 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4382 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2231_0528 :
    rowColumnCheck integerGrams directData pair2231 528 = true :=
  row_decoded_column integerGrams directData pair2231 pair0528 528 pair_query0528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0528 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231
    pair0528 57 65 8 28 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2231.permutations pair_query0528.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2231 pair0528 2231 528 34 1 9 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0528 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 8 28 65 84 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3827 ordered_query1941 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 28
    8 65 118 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3847 ordered_query0601 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 8 28 57 118 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4363 ordered_query1933 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 28
    8 57 84 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4383 ordered_query0593 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2231_0755 :
    rowColumnCheck integerGrams directData pair2231 755 = true :=
  row_decoded_column integerGrams directData pair2231 pair0755 755 pair_query0755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0755 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231
    pair0755 57 65 12 29 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2231.permutations pair_query0755.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2231 pair0755 2231 755 34 1 9 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0755 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 12 29 65 80 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3831 ordered_query2008 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 29
    12 65 114 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3848 ordered_query0869 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 12 29 57 114 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250
    IntegerQuarticData.mixed3 ordered_query4367 ordered_query2000 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 65 29 12 57 80 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4384 ordered_query0861 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2231_0966 :
    rowColumnCheck integerGrams directData pair2231 966 = true :=
  row_decoded_column integerGrams directData pair2231 pair0966 966 pair_query0966.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair0966 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231 pair0966 57 65 16 30 0 0 0 0 0 pair_query2231.permutations pair_query0966.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2231 pair0966 2231 966 34 1 9 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2231 pair_query0966 holo_map034 holo_dim1 holo_nums1 entry_holo1_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    16 30 65 18 2 10 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3835 ordered_query2075 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 30 16 65 48 2 10 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3849 ordered_query1137 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 16 30 57 48 2 18 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4371 ordered_query2067
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 30 16 57 18 2 18 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4385 ordered_query1129 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) )) scalar065_10)

theorem coefficient_2231_1017 :
    rowColumnCheck integerGrams directData pair2231 1017 = true :=
  row_decoded_column integerGrams directData pair2231 pair1017 1017 pair_query1017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1017 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231 pair1017 57 65 17 31 0 0 0 0 0 pair_query2231.permutations pair_query1017.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2231 pair1017 2231 1017 34 1 9 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1017 holo_map034 holo_dim1 holo_nums1 entry_holo1_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 17 31 65 26 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3836 ordered_query2142 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 31 17 65 56 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3850 ordered_query1204 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 17 31 57 56 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4372 ordered_query2134
    First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 31 17 57 26 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4386 ordered_query1196 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2231_1067 :
    rowColumnCheck integerGrams directData pair2231 1067 = true :=
  row_decoded_column integerGrams directData pair2231 pair1067 1067 pair_query1067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231 pair1067 57 65 18 32 0 0 0 0 0 pair_query2231.permutations pair_query1067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2231 pair1067 2231 1067 34 1 9 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1067 holo_map034 holo_dim1 holo_nums1 entry_holo1_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 18 32 65 154 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3837 ordered_query2209 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 32 18 65 184 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3851 ordered_query1271 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 18 32 57 184 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4373 ordered_query2201
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 32 18 57 154 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4387 ordered_query1263 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2231_1116 :
    rowColumnCheck integerGrams directData pair2231 1116 = true :=
  row_decoded_column integerGrams directData pair2231 pair1116 1116 pair_query1116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231 pair1116 57 65 19 33 0 0 0 0 0 pair_query2231.permutations pair_query1116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2231 pair1116 2231 1116 34 1 9 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1116 holo_map034 holo_dim1 holo_nums1 entry_holo1_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 19 33 65 146 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3838 ordered_query2276 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 33 19 65 176 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3852 ordered_query1338 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 19 33 57 176 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4374 ordered_query2268
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 33 19 57 146 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4388 ordered_query1330 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2231_1164 :
    rowColumnCheck integerGrams directData pair2231 1164 = true :=
  row_decoded_column integerGrams directData pair2231 pair1164 1164 pair_query1164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1164 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231 pair1164 57 65 20 34 0 0 0 0 0 pair_query2231.permutations pair_query1164.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2231 pair1164 2231 1164 34 1 9 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1164 holo_map034 holo_dim1 holo_nums1 entry_holo1_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 20 34 65 22 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3839 ordered_query2343 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 34 20 65 52 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3853 ordered_query1405 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 20 34 57 52 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4375 ordered_query2335
    First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 34 20 57 22 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4389 ordered_query1397 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2231_1211 :
    rowColumnCheck integerGrams directData pair2231 1211 = true :=
  row_decoded_column integerGrams directData pair2231 pair1211 1211 pair_query1211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1211 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231 pair1211 57 65 21 35 0 0 0 0 0 pair_query2231.permutations pair_query1211.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2231 pair1211 2231 1211 34 1 9 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1211 holo_map034 holo_dim1 holo_nums1 entry_holo1_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 21 35 65 86 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3840 ordered_query2410 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 35 21 65 116 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3854 ordered_query1472 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 21 35 57 116 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4376 ordered_query2402
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 35 21 57 86 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4390 ordered_query1464 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2231_1257 :
    rowColumnCheck integerGrams directData pair2231 1257 = true :=
  row_decoded_column integerGrams directData pair2231 pair1257 1257 pair_query1257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1257 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231 pair1257 57 65 22 36 0 0 0 0 0 pair_query2231.permutations pair_query1257.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2231 pair1257 2231 1257 34 1 9 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2231 pair_query1257 holo_map034 holo_dim1 holo_nums1 entry_holo1_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 22 36 65 82 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3841 ordered_query2477 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 36 22 65 112 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3855 ordered_query1539 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 22 36 57 112 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4377 ordered_query2469
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 36 22 57 82 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4391 ordered_query1531 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2231_1821 :
    rowColumnCheck integerGrams directData pair2231 1821 = true :=
  row_decoded_column integerGrams directData pair2231 pair1821 1821 pair_query1821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair1821 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2231 pair1821 57 65 37 45 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2231.permutations
    pair_query1821.permutations (row_hnum_of_cached_queries integerGrams directData pair2231 pair1821 2231 1821 34 1 9 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2231
    pair_query1821 holo_map034 holo_dim1 holo_nums1 entry_holo1_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 45 65 17 1 30 28 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3856 ordered_query3080 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1228 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 45 37 65 51 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3864 ordered_query2544
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 37 45 57 51 2 25 21 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4392 ordered_query3072 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 45 37 57 17 1 38 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query4400 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1540 (by decide +kernel) )) scalar057_01)

theorem coefficient_2231_2004 :
    rowColumnCheck integerGrams directData pair2231 2004 = true :=
  row_decoded_column integerGrams directData pair2231 pair2004 2004 pair_query2004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair2004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231 pair2004 57 65 44 46 0 0 0 0 0 pair_query2231.permutations pair_query2004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2231 pair2004 2231 2004 34 1 9 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2231 pair_query2004 holo_map034 holo_dim1 holo_nums1 entry_holo1_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 44 46 65 19 2 24 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3863 ordered_query3147 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 46 44 65 49 2 24 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3865 ordered_query3013 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 44 46 57 49 2 26 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4399 ordered_query3139 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 46
    44 57 19 2 26 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4401 ordered_query3005 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2231_2076 :
    rowColumnCheck integerGrams directData pair2231 2076 = true :=
  row_decoded_column integerGrams directData pair2231 pair2076 2076 pair_query2076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair2076 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2231 pair2076 57 65 47 55 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2231.permutations
    pair_query2076.permutations (row_hnum_of_cached_queries integerGrams directData pair2231 pair2076 2231 2076 34 1 9 8 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2231
    pair_query2076 holo_map034 holo_dim1 holo_nums1 entry_holo1_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 55 65 1 1 30 28 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query3866 ordered_query3750 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 55 47 65 35 2 24 20 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3874 ordered_query3214 First066Data.first066_mixed_map035
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 47 55 57 35 2 25 21 28 1 1 (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4402 ordered_query3742 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 55 47 57 1 1 38 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4410 ordered_query3206
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1540 (by decide +kernel) )) scalar057_01)

theorem coefficient_2231_2189 :
    rowColumnCheck integerGrams directData pair2231 2189 = true :=
  row_decoded_column integerGrams directData pair2231 pair2189 2189 pair_query2189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair2189 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231 pair2189 57 65 54 56 0 0 0 0 0 pair_query2231.permutations pair_query2189.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2231 pair2189 2231 2189 34 1 9 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2231 pair_query2189 holo_map034 holo_dim1 holo_nums1 entry_holo1_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 54 56 65 3 2 24 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3873 ordered_query3817 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 56 54 65 33 2 24 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3875 ordered_query3683 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 54 56 57 33 2 26 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4409 ordered_query3809
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 56 54 57 3 2 26 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4411 ordered_query3675 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_2231_2231 :
    rowColumnCheck integerGrams directData pair2231 2231 = true :=
  row_decoded_column integerGrams directData pair2231 pair2231 2231 pair_query2231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair2231 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2231 pair2231 57 65 57 65 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query2231.permutations
    pair_query2231.permutations (row_hnum_of_cached_queries integerGrams directData pair2231 pair2231 2231 2231 34 1 9 9 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query2231
    pair_query2231 holo_map034 holo_dim1 holo_nums1 entry_holo1_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 57 65 65 0 0 57 65 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query3876 ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3884 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 65 57 65 34 1 9 9 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query3884 ordered_query3884 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 57 65 57 34 1 19 19 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query4412 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0779 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 65 65 57 57 0 0 65 57 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query4420 ordered_query3876
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4412 (by decide +kernel) )) scalar057_06)

theorem coefficient_2231_2274 :
    rowColumnCheck integerGrams directData pair2231 2274 = true :=
  row_decoded_column integerGrams directData pair2231 pair2274 2274 pair_query2274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2231 pair2274 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2231 pair2274 57 65 64 66 0 0 0 0 0 pair_query2231.permutations pair_query2274.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2231 pair2274 2231 2274 34 1 9 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2231 pair_query2274 holo_map034 holo_dim1 holo_nums1 entry_holo1_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 64 66 65 2 1 9 39 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3883 ordered_query4487 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0399 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 66 64 65 32 1 9 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3885 ordered_query4353 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0399 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 64 66 57 32 1 29 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4419 ordered_query4479
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 66 64 57 2 1 29 19 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4421 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1179 (by decide +kernel) )) scalar065_10)

theorem coefficient_2232_0030 :
    rowColumnCheck integerGrams directData pair2232 30 = true :=
  row_decoded_column integerGrams directData pair2232 pair0030 30 pair_query0030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair0030 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2232 pair0030 57 66 0 30 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query2232.permutations
    pair_query0030.permutations (row_hnum_of_cached_queries integerGrams directData pair2232 pair0030 2232 30 32 1 9 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query2232
    pair_query0030 holo_map032 holo_dim1 holo_nums1 entry_holo1_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 0 30 66 16 1 10 9 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query3819 ordered_query2076 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0409 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 30 0 66 48 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3849 ordered_query0066 First066Data.first066_mixed_map048
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 0 30 57 48 2 17 1 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query4422 ordered_query2067 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 30 0 57 16 1 19 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query4452 ordered_query0057
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0760 (by decide +kernel) )) scalar057_05)

theorem coefficient_2232_0097 :
    rowColumnCheck integerGrams directData pair2232 97 = true :=
  row_decoded_column integerGrams directData pair2232 pair0097 97 pair_query0097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair0097 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232
    pair0097 57 66 1 31 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2232.permutations pair_query0097.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2232 pair0097 2232 97 32 1 9 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2232 pair_query0097 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 1 31 66 24 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3820 ordered_query2143 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 31
    1 66 56 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3850 ordered_query0133 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 1 31 57 56 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4423 ordered_query2134 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 31
    1 57 24 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4453 ordered_query0124 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_2232_0163 :
    rowColumnCheck integerGrams directData pair2232 163 = true :=
  row_decoded_column integerGrams directData pair2232 pair0163 163 pair_query0163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair0163 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232
    pair0163 57 66 2 32 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2232.permutations pair_query0163.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2232 pair0163 2232 163 32 1 9 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2232 pair_query0163 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 2 32 66 152 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3821 ordered_query2210 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 32
    2 66 184 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3851 ordered_query0200 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 2 32 57 184 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4424 ordered_query2201 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 32
    2 57 152 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4454 ordered_query0191 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_2232_0228 :
    rowColumnCheck integerGrams directData pair2232 228 = true :=
  row_decoded_column integerGrams directData pair2232 pair0228 228 pair_query0228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair0228 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232
    pair0228 57 66 3 33 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2232.permutations pair_query0228.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2232 pair0228 2232 228 32 1 9 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2232 pair_query0228 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0183 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 3 33 66 144 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3822 ordered_query2277 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 33
    3 66 176 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3852 ordered_query0267 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 3 33 57 176 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4425 ordered_query2268 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 33
    3 57 144 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4455 ordered_query0258 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_2232_0292 :
    rowColumnCheck integerGrams directData pair2232 292 = true :=
  row_decoded_column integerGrams directData pair2232 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair0292 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232
    pair0292 57 66 4 34 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2232.permutations pair_query0292.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2232 pair0292 2232 292 32 1 9 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2232 pair_query0292 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0184 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 4 34 66 20 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3823 ordered_query2344 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 34
    4 66 52 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3853 ordered_query0334 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 4 34 57 52 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4426 ordered_query2335 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 34
    4 57 20 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4456 ordered_query0325 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_2232_0535 :
    rowColumnCheck integerGrams directData pair2232 535 = true :=
  row_decoded_column integerGrams directData pair2232 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair0535 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232
    pair0535 57 66 8 35 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2232.permutations pair_query0535.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2232 pair0535 2232 535 32 1 9 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2232 pair_query0535 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 8 35 66 84 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3827 ordered_query2411 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 35
    8 66 116 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3854 ordered_query0602 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 8 35 57 116 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query4430 ordered_query2402 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 35
    8 57 84 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4457 ordered_query0593 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_2232_0762 :
    rowColumnCheck integerGrams directData pair2232 762 = true :=
  row_decoded_column integerGrams directData pair2232 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair0762 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232
    pair0762 57 66 12 36 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2232.permutations pair_query0762.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2232 pair0762 2232 762 32 1 9 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2232 pair_query0762 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 12 36 66 80 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3831 ordered_query2478 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 36
    12 66 112 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3855 ordered_query0870 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 12 36 57 112 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250
    IntegerQuarticData.mixed3 ordered_query4434 ordered_query2469 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 36 12 57 80 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query4458 ordered_query0861 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_2232_0959 :
    rowColumnCheck integerGrams directData pair2232 959 = true :=
  row_decoded_column integerGrams directData pair2232 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair0959 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232 pair0959 57 66 16 23 0 0 0 0 0 pair_query2232.permutations pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2232 pair0959 2232 959 32 1 9 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2232 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    16 23 66 18 2 10 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3835 ordered_query1607 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 23 16 66 50 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3842 ordered_query1138 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 16 23 57 50 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4438 ordered_query1598
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 23 16 57 18 2 19 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4445 ordered_query1129 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) )) scalar065_10)

theorem coefficient_2232_1010 :
    rowColumnCheck integerGrams directData pair2232 1010 = true :=
  row_decoded_column integerGrams directData pair2232 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair1010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232 pair1010 57 66 17 24 0 0 0 0 0 pair_query2232.permutations pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2232 pair1010 2232 1010 32 1 9 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2232 pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 17 24 66 26 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3836 ordered_query1674 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 24 17 66 58 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3843 ordered_query1205 First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 17 24 57 58 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4439 ordered_query1665
    First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 24 17 57 26 3 13 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4446 ordered_query1196 First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2232_1060 :
    rowColumnCheck integerGrams directData pair2232 1060 = true :=
  row_decoded_column integerGrams directData pair2232 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair1060 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232 pair1060 57 66 18 25 0 0 0 0 0 pair_query2232.permutations pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2232 pair1060 2232 1060 32 1 9 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2232 pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 18 25 66 154 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3837 ordered_query1741 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 25 18 66 186 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3844 ordered_query1272 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 18 25 57 186 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4440 ordered_query1732
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 25 18 57 154 3 13 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4447 ordered_query1263 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2232_1109 :
    rowColumnCheck integerGrams directData pair2232 1109 = true :=
  row_decoded_column integerGrams directData pair2232 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair1109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232 pair1109 57 66 19 26 0 0 0 0 0 pair_query2232.permutations pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2232 pair1109 2232 1109 32 1 9 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2232 pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 19 26 66 146 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3838 ordered_query1808 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 26 19 66 178 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3845 ordered_query1339 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 19 26 57 178 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4441 ordered_query1799
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 26 19 57 146 3 13 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4448 ordered_query1330 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2232_1157 :
    rowColumnCheck integerGrams directData pair2232 1157 = true :=
  row_decoded_column integerGrams directData pair2232 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair1157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232 pair1157 57 66 20 27 0 0 0 0 0 pair_query2232.permutations pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2232 pair1157 2232 1157 32 1 9 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2232 pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 20 27 66 22 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3839 ordered_query1875 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 27 20 66 54 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3846 ordered_query1406 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 20 27 57 54 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4442 ordered_query1866
    First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 27 20 57 22 3 13 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4449 ordered_query1397 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2232_1204 :
    rowColumnCheck integerGrams directData pair2232 1204 = true :=
  row_decoded_column integerGrams directData pair2232 pair1204 1204 pair_query1204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair1204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232 pair1204 57 66 21 28 0 0 0 0 0 pair_query2232.permutations pair_query1204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2232 pair1204 2232 1204 32 1 9 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2232 pair_query1204 holo_map032 holo_dim1 holo_nums1 entry_holo1_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 21 28 66 86 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3840 ordered_query1942 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 28 21 66 118 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3847 ordered_query1473 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 21 28 57 118 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4443 ordered_query1933
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 28 21 57 86 3 13 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4450 ordered_query1464 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2232_1250 :
    rowColumnCheck integerGrams directData pair2232 1250 = true :=
  row_decoded_column integerGrams directData pair2232 pair1250 1250 pair_query1250.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair1250 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232 pair1250 57 66 22 29 0 0 0 0 0 pair_query2232.permutations pair_query1250.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2232 pair1250 2232 1250 32 1 9 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2232 pair_query1250 holo_map032 holo_dim1 holo_nums1 entry_holo1_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 22 29 66 82 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3841 ordered_query2009 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 29 22 66 114 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3848 ordered_query1540 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 22 29 57 114 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4444 ordered_query2000
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 29 22 57 82 3 13 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query4451 ordered_query1531 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_2232_1822 :
    rowColumnCheck integerGrams directData pair2232 1822 = true :=
  row_decoded_column integerGrams directData pair2232 pair1822 1822 pair_query1822.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair1822 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2232 pair1822 57 66 37 46 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2232.permutations
    pair_query1822.permutations (row_hnum_of_cached_queries integerGrams directData pair2232 pair1822 2232 1822 32 1 9 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2232
    pair_query1822 holo_map032 holo_dim1 holo_nums1 entry_holo1_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 37 46 66 17 1 30 29 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3856 ordered_query3148 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 46 37 66 49 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3865 ordered_query2545
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 37 46 57 49 2 25 21 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4459 ordered_query3139 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 46 37 57 17 1 39 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query4468 ordered_query2536 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1580 (by decide +kernel) )) scalar057_01)

theorem coefficient_2232_2003 :
    rowColumnCheck integerGrams directData pair2232 2003 = true :=
  row_decoded_column integerGrams directData pair2232 pair2003 2003 pair_query2003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair2003 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232 pair2003 57 66 44 45 0 0 0 0 0 pair_query2232.permutations pair_query2003.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2232 pair2003 2232 2003 32 1 9 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2232 pair_query2003 holo_map032 holo_dim1 holo_nums1 entry_holo1_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 44 45 66 19 2 24 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3863 ordered_query3081 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 45 44 66 51 2 24 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3864 ordered_query3014 First066Data.first066_mixed_map051
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 44 45 57 51 2 27 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query4466 ordered_query3072 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 45
    44 57 19 2 27 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4467 ordered_query3005 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2232_2077 :
    rowColumnCheck integerGrams directData pair2232 2077 = true :=
  row_decoded_column integerGrams directData pair2232 pair2077 2077 pair_query2077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair2077 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2232 pair2077 57 66 47 56 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2232.permutations
    pair_query2077.permutations (row_hnum_of_cached_queries integerGrams directData pair2232 pair2077 2232 2077 32 1 9 8 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2232
    pair_query2077 holo_map032 holo_dim1 holo_nums1 entry_holo1_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 47 56 66 1 1 30 29 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query3866 ordered_query3818 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1229 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 56 47 66 33 2 24 20 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3875 ordered_query3215 First066Data.first066_mixed_map033
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 47 56 57 33 2 25 21 28 1 1 (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query4469 ordered_query3809 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 66 56 47 57 1 1 39 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query4478 ordered_query3206
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1580 (by decide +kernel) )) scalar057_01)

theorem coefficient_2232_2188 :
    rowColumnCheck integerGrams directData pair2232 2188 = true :=
  row_decoded_column integerGrams directData pair2232 pair2188 2188 pair_query2188.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2232 pair2188 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2232 pair2188 57 66 54 55 0 0 0 0 0 pair_query2232.permutations pair_query2188.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2232 pair2188 2232 2188 32 1 9 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2232 pair_query2188 holo_map032 holo_dim1 holo_nums1 entry_holo1_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    57 54 55 66 3 2 24 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3873 ordered_query3751 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 55 54 66 35 2 24 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3874 ordered_query3684 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 54 55 57 35 2 27 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4476 ordered_query3742
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 55 54 57 3 2 27 21 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4477 ordered_query3675 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
