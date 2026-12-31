/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First047/ColumnBatches/Batch001.coefficient_2070_0740
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2070_0740 :
    rowColumnCheck integerGrams directData pair2070 740 = true :=
  row_decoded_column integerGrams directData pair2070 pair0740 740 pair_query0740.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair0740 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2070
    pair0740 47 49 12 14 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2070.permutations pair_query0740.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2070 pair0740 2070 740 136 1 8 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2070 pair_query0740 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12 14 49 81 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3161 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 14 12 49 217 3 7 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3163 ordered_query0853 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 49 12 14 47 217 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3295 ordered_query0985 mixed_map217
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 14 12 47 81 2 12 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3297 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_2070_0795 :
    rowColumnCheck integerGrams directData pair2070 795 = true :=
  row_decoded_column integerGrams directData pair2070 pair0795 795 pair_query0795.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair0795 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2070 pair0795 47 49 13 15 0 0 0 0 0 pair_query2070.permutations pair_query0795.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2070 pair0795 2070 795 136 1 8 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2070 pair_query0795 holo_map136 holo_dim1 holo_nums1 entry_holo1_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 13 15 49 89 3 7 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3162 ordered_query1054 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 15 13 49 209 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3164 ordered_query0920 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 13 15 47 209 3 9 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3296 ordered_query1052 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 15 13 47 89 3 9 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3298 ordered_query0918 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_2070_0954 :
    rowColumnCheck integerGrams directData pair2070 954 = true :=
  row_decoded_column integerGrams directData pair2070 pair0954 954 pair_query0954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair0954 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2070
    pair0954 47 49 16 18 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2070.permutations pair_query0954.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2070 pair0954 2070 954 136 1 8 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2070 pair_query0954 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 16 18 49 19 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3165 ordered_query1255 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 18
    16 49 155 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3167 ordered_query1121 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 16 18 47 155 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3299
    ordered_query1253 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 18 16 47 19 2 12 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3301 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_2070_1005 :
    rowColumnCheck integerGrams directData pair2070 1005 = true :=
  row_decoded_column integerGrams directData pair2070 pair1005 1005 pair_query1005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1005 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2070 pair1005 47 49 17 19 0 0 0 0 0 pair_query2070.permutations pair_query1005.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2070 pair1005 2070 1005 136 1 8 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1005 holo_map136 holo_dim1 holo_nums1 entry_holo1_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 17 19 49 27 3 7 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3166 ordered_query1322 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 19 17 49 147 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3168 ordered_query1188 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 17 19 47 147 3 9 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3300 ordered_query1320 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 19 17 47 27 3 9 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3302 ordered_query1186 mixed_map027
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_2070_1290 :
    rowColumnCheck integerGrams directData pair2070 1290 = true :=
  row_decoded_column integerGrams directData pair2070 pair1290 1290 pair_query1290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1290 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2070
    pair1290 47 49 23 25 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2070.permutations pair_query1290.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2070 pair1290 2070 1290 136 1 8 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1290 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 23 25 49 51 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3172 ordered_query1724 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 25
    23 49 187 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3174 ordered_query1590 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 23 25 47 187 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3306
    ordered_query1722 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 25 23 47 51 2 12 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3308 ordered_query1588 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_2070_1334 :
    rowColumnCheck integerGrams directData pair2070 1334 = true :=
  row_decoded_column integerGrams directData pair2070 pair1334 1334 pair_query1334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1334 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2070 pair1334 47 49 24 26 0 0 0 0 0 pair_query2070.permutations pair_query1334.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2070 pair1334 2070 1334 136 1 8 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1334 holo_map136 holo_dim1 holo_nums1 entry_holo1_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 24 26 49 59 3 7 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3173 ordered_query1791 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 26 24 49 179 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3175 ordered_query1657 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 24 26 47 179 3 9 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3307 ordered_query1789 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 26 24 47 59 3 9 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3309 ordered_query1655 mixed_map059
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_2070_1577 :
    rowColumnCheck integerGrams directData pair2070 1577 = true :=
  row_decoded_column integerGrams directData pair2070 pair1577 1577 pair_query1577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1577 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2070
    pair1577 47 49 30 32 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2070.permutations pair_query1577.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2070 pair1577 2070 1577 136 1 8 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1577 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 30 32 49 49 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3179 ordered_query2193 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 32
    30 49 185 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3181 ordered_query2059 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 30 32 47 185 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3313 ordered_query2191 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 32
    30 47 49 2 12 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3315 ordered_query2057 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_2070_1614 :
    rowColumnCheck integerGrams directData pair2070 1614 = true :=
  row_decoded_column integerGrams directData pair2070 pair1614 1614 pair_query1614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1614 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2070 pair1614 47 49 31 33 0 0 0 0 0 pair_query2070.permutations pair_query1614.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2070 pair1614 2070 1614 136 1 8 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1614 holo_map136 holo_dim1 holo_nums1 entry_holo1_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 31 33 49 57 3 7 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3180 ordered_query2260 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 33 31 49 177 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3182 ordered_query2126 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 31 33 47 177 3 9 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3314 ordered_query2258
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 33 31 47 57 3 9 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3316 ordered_query2124 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_2070_1815 :
    rowColumnCheck integerGrams directData pair2070 1815 = true :=
  row_decoded_column integerGrams directData pair2070 pair1815 1815 pair_query1815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1815 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2070 pair1815 47 49 37 39 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2070.permutations
    pair_query1815.permutations (row_hnum_of_cached_queries integerGrams directData pair2070 pair1815 2070 1815 136 1 8 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2070
    pair_query1815 holo_map136 holo_dim1 holo_nums1 entry_holo1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 39 49 16 1 20 32 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3186 ordered_query2662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0832 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 39 37 49 152 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3188 ordered_query2528
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 37 39 47 152 2 21 25 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3320 ordered_query2660 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 37 47 16 1 22 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3322 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0910 (by decide +kernel) )) scalar057_01)

theorem coefficient_2070_1845 :
    rowColumnCheck integerGrams directData pair2070 1845 = true :=
  row_decoded_column integerGrams directData pair2070 pair1845 1845 pair_query1845.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair1845 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2070 pair1845 47 49 38 40 0 0 0 0 0 pair_query2070.permutations pair_query1845.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2070 pair1845 2070 1845 136 1 8 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2070 pair_query1845 holo_map136 holo_dim1 holo_nums1 entry_holo1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 38 40 49 24 2 20 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3187 ordered_query2729 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 40 38 49 144 2 20 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3189 ordered_query2595 First066Data.first066_mixed_map144
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 38 40 47 144 2 22 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query3321 ordered_query2727 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 40
    38 47 24 2 22 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3323 ordered_query2593 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2070_2070 :
    rowColumnCheck integerGrams directData pair2070 2070 = true :=
  row_decoded_column integerGrams directData pair2070 pair2070 2070 pair_query2070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair2070 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2070 pair2070 47 49 47 49 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query2070.permutations
    pair_query2070.permutations (row_hnum_of_cached_queries integerGrams directData pair2070 pair2070 2070 2070 136 1 8 8 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query2070
    pair_query2070 holo_map136 holo_dim1 holo_nums1 entry_holo1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 49 49 0 0 47 49 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3198 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 49 47 49 136 1 8 8 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query3198 ordered_query3198 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 47 49 47 136 1 18 18 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query3330 ordered_query3330 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    49 47 47 0 0 49 47 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3332 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3330 (by decide +kernel) )) scalar057_06)

theorem coefficient_2070_2090 :
    rowColumnCheck integerGrams directData pair2070 2090 = true :=
  row_decoded_column integerGrams directData pair2070 pair2090 2090 pair_query2090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair2090 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2070 pair2090 47 49 48 50 0 0 0 0 0 pair_query2070.permutations pair_query2090.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2070 pair2090 2070 2090 136 1 8 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2070 pair_query2090 holo_map136 holo_dim1 holo_nums1 entry_holo1_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 48 50 49 8 1 8 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3197 ordered_query3399 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0358 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 50 48 49 128 1 8 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3199 ordered_query3265 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 48 50 47 128 1 28 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3331 ordered_query3397 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 50 48 47 8 1 28 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3333
    ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1138 (by decide +kernel) )) scalar065_10)

theorem coefficient_2070_2225 :
    rowColumnCheck integerGrams directData pair2070 2225 = true :=
  row_decoded_column integerGrams directData pair2070 pair2225 2225 pair_query2225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair2225 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2070 pair2225 47 49 57 59 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2070.permutations
    pair_query2225.permutations (row_hnum_of_cached_queries integerGrams directData pair2070 pair2225 2070 2225 136 1 8 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2070
    pair_query2225 holo_map136 holo_dim1 holo_nums1 entry_holo1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 59 49 1 1 20 32 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0832 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 59 57 49 137 2 20 24 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3208 ordered_query3868 mixed_map137 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 57 59 47 137 2 21 25 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query3340 ordered_query4000 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    59 57 47 1 1 22 30 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3342 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0910 (by decide +kernel) )) scalar057_01)

theorem coefficient_2070_2235 :
    rowColumnCheck integerGrams directData pair2070 2235 = true :=
  row_decoded_column integerGrams directData pair2070 pair2235 2235 pair_query2235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2070 pair2235 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2070 pair2235 47 49 58 60 0 0 0 0 0 pair_query2070.permutations pair_query2235.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2070 pair2235 2070 2235 136 1 8 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2070 pair_query2235 holo_map136 holo_dim1 holo_nums1 entry_holo1_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 58 60 49 9 2 20 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3207 ordered_query4069 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 60 58 49 129 2 20 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3209 ordered_query3935 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0587 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 58 60 47 129 2 22 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3341 ordered_query4067 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 60 58 47 9 2 22 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3343
    ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) )) scalar065_10)

theorem coefficient_2071_0003 :
    rowColumnCheck integerGrams directData pair2071 3 = true :=
  row_decoded_column integerGrams directData pair2071 pair0003 3 pair_query0003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair0003 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2071 pair0003 47 50 0 3 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query2071.permutations
    pair_query0003.permutations (row_hnum_of_cached_queries integerGrams directData pair2071 pair0003 2071 3 128 1 8 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query2071
    pair_query0003 holo_map128 holo_dim1 holo_nums1 entry_holo1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 3 50 17 1 10 3 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query3149 ordered_query0251 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0403 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 3 0 50 145 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3152 ordered_query0050 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 0 3 47 145 2 17 1 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540)
    IntegerQuarticData.mixed2 ordered_query3350 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    3 0 47 17 1 13 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3353 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0520 (by decide +kernel) )) scalar057_05)

theorem coefficient_2071_0068 :
    rowColumnCheck integerGrams directData pair2071 68 = true :=
  row_decoded_column integerGrams directData pair2071 pair0068 68 pair_query0068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair0068 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071 pair0068 47 50 1 2 0 0 0 0 0 pair_query2071.permutations pair_query0068.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2071 pair0068 2071 68 128 1 8 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2071 pair_query0068 holo_map128 holo_dim1 holo_nums1 entry_holo1_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    1 2 50 25 2 10 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3150 ordered_query0184 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 2 1 50 153 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3151 ordered_query0117 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 1 2 47 153 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3351 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 2 1 47 25 2 19 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3352 ordered_query0114 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) )) scalar065_10)

theorem coefficient_2071_0265 :
    rowColumnCheck integerGrams directData pair2071 265 = true :=
  row_decoded_column integerGrams directData pair2071 pair0265 265 pair_query0265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair0265 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071
    pair0265 47 50 4 7 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2071.permutations pair_query0265.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2071 pair0265 2071 265 128 1 8 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2071 pair_query0265 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4 7 50 21 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3153 ordered_query0519 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 7 4 50 149 3 7 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3156 ordered_query0318 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 4 7 47 149 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3354 ordered_query0516 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 7 4 47 21 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3357 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_2071_0326 :
    rowColumnCheck integerGrams directData pair2071 326 = true :=
  row_decoded_column integerGrams directData pair2071 pair0326 326 pair_query0326.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair0326 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071 pair0326 47 50 5 6 0 0 0 0 0 pair_query2071.permutations pair_query0326.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2071 pair0326 2071 326 128 1 8 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2071 pair_query0326 holo_map128 holo_dim1 holo_nums1 entry_holo1_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 5 6 50 29 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3154 ordered_query0452 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 6 5 50 157 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3155 ordered_query0385 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 5 6 47 157 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3355 ordered_query0449 mixed_map157 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 6 5 47 29 3 10 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3356 ordered_query0382 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_2071_0511 :
    rowColumnCheck integerGrams directData pair2071 511 = true :=
  row_decoded_column integerGrams directData pair2071 pair0511 511 pair_query0511.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair0511 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071
    pair0511 47 50 8 11 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2071.permutations pair_query0511.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2071 pair0511 2071 511 128 1 8 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2071 pair_query0511 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 11 50 85 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3157 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 11 8 50 213 3 7 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3160 ordered_query0586 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 8 11 47 213 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3358 ordered_query0784 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 8 47 85 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3361 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_2071_0568 :
    rowColumnCheck integerGrams directData pair2071 568 = true :=
  row_decoded_column integerGrams directData pair2071 pair0568 568 pair_query0568.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair0568 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071 pair0568 47 50 9 10 0 0 0 0 0 pair_query2071.permutations pair_query0568.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2071 pair0568 2071 568 128 1 8 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2071 pair_query0568 holo_map128 holo_dim1 holo_nums1 entry_holo1_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 9 10 50 93 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3158 ordered_query0720 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 10 9 50 221 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3159 ordered_query0653 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 9 10 47 221 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3359 ordered_query0717 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 10 9 47 93 3 10 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3360 ordered_query0650 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_2071_0741 :
    rowColumnCheck integerGrams directData pair2071 741 = true :=
  row_decoded_column integerGrams directData pair2071 pair0741 741 pair_query0741.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair0741 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071
    pair0741 47 50 12 15 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2071.permutations pair_query0741.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2071 pair0741 2071 741 128 1 8 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2071 pair_query0741 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12 15 50 81 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3161 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 15 12 50 209 3 7 1 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3164 ordered_query0854 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 50 12 15 47 209 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3362 ordered_query1052 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 15 12 47 81 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3365 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_2071_0794 :
    rowColumnCheck integerGrams directData pair2071 794 = true :=
  row_decoded_column integerGrams directData pair2071 pair0794 794 pair_query0794.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair0794 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071 pair0794 47 50 13 14 0 0 0 0 0 pair_query2071.permutations pair_query0794.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2071 pair0794 2071 794 128 1 8 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2071 pair_query0794 holo_map128 holo_dim1 holo_nums1 entry_holo1_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 13 14 50 89 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3162 ordered_query0988 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 14 13 50 217 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3163 ordered_query0921 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 13 14 47 217 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3363 ordered_query0985 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 14 13 47 89 3 10 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3364 ordered_query0918 mixed_map089
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_2071_0955 :
    rowColumnCheck integerGrams directData pair2071 955 = true :=
  row_decoded_column integerGrams directData pair2071 pair0955 955 pair_query0955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair0955 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071
    pair0955 47 50 16 19 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2071.permutations pair_query0955.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2071 pair0955 2071 955 128 1 8 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2071 pair_query0955 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 16 19 50 19 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3165 ordered_query1323 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 19
    16 50 147 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3168 ordered_query1122 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 16 19 47 147 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3366
    ordered_query1320 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 19 16 47 19 2 13 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3369 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_2071_1004 :
    rowColumnCheck integerGrams directData pair2071 1004 = true :=
  row_decoded_column integerGrams directData pair2071 pair1004 1004 pair_query1004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair1004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071 pair1004 47 50 17 18 0 0 0 0 0 pair_query2071.permutations pair_query1004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2071 pair1004 2071 1004 128 1 8 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2071 pair_query1004 holo_map128 holo_dim1 holo_nums1 entry_holo1_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 17 18 50 27 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3166 ordered_query1256 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 18 17 50 155 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3167 ordered_query1189 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 17 18 47 155 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3367 ordered_query1253 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 18 17 47 27 3 10 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3368 ordered_query1186 mixed_map027
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_2071_1291 :
    rowColumnCheck integerGrams directData pair2071 1291 = true :=
  row_decoded_column integerGrams directData pair2071 pair1291 1291 pair_query1291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair1291 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071
    pair1291 47 50 23 26 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2071.permutations pair_query1291.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2071 pair1291 2071 1291 128 1 8 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2071 pair_query1291 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 23 26 50 51 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3172 ordered_query1792 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 26
    23 50 179 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3175 ordered_query1591 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 23 26 47 179 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3373
    ordered_query1789 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 26 23 47 51 2 13 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3376 ordered_query1588 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_2071_1333 :
    rowColumnCheck integerGrams directData pair2071 1333 = true :=
  row_decoded_column integerGrams directData pair2071 pair1333 1333 pair_query1333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair1333 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071 pair1333 47 50 24 25 0 0 0 0 0 pair_query2071.permutations pair_query1333.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2071 pair1333 2071 1333 128 1 8 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2071 pair_query1333 holo_map128 holo_dim1 holo_nums1 entry_holo1_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 24 25 50 59 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3173 ordered_query1725 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 25 24 50 187 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3174 ordered_query1658 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 24 25 47 187 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3374 ordered_query1722 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 25 24 47 59 3 10 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3375 ordered_query1655 mixed_map059
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_2071_1578 :
    rowColumnCheck integerGrams directData pair2071 1578 = true :=
  row_decoded_column integerGrams directData pair2071 pair1578 1578 pair_query1578.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair1578 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071
    pair1578 47 50 30 33 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2071.permutations pair_query1578.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2071 pair1578 2071 1578 128 1 8 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2071 pair_query1578 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 30 33 50 49 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3179 ordered_query2261 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 33
    30 50 177 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3182 ordered_query2060 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 30 33 47 177 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3380 ordered_query2258 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 33
    30 47 49 2 13 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3383 ordered_query2057 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_2071_1613 :
    rowColumnCheck integerGrams directData pair2071 1613 = true :=
  row_decoded_column integerGrams directData pair2071 pair1613 1613 pair_query1613.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair1613 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071 pair1613 47 50 31 32 0 0 0 0 0 pair_query2071.permutations pair_query1613.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2071 pair1613 2071 1613 128 1 8 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2071 pair_query1613 holo_map128 holo_dim1 holo_nums1 entry_holo1_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 31 32 50 57 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3180 ordered_query2194 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 32 31 50 185 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3181 ordered_query2127 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 31 32 47 185 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3381 ordered_query2191
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 32 31 47 57 3 10 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3382 ordered_query2124 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_2071_1816 :
    rowColumnCheck integerGrams directData pair2071 1816 = true :=
  row_decoded_column integerGrams directData pair2071 pair1816 1816 pair_query1816.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair1816 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2071 pair1816 47 50 37 40 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2071.permutations
    pair_query1816.permutations (row_hnum_of_cached_queries integerGrams directData pair2071 pair1816 2071 1816 128 1 8 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2071
    pair_query1816 holo_map128 holo_dim1 holo_nums1 entry_holo1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 40 50 16 1 20 33 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3186 ordered_query2730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0833 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 40 37 50 144 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3189 ordered_query2529
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 37 40 47 144 2 21 25 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3387 ordered_query2727 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 37 47 16 1 23 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3390 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0950 (by decide +kernel) )) scalar057_01)

theorem coefficient_2071_1844 :
    rowColumnCheck integerGrams directData pair2071 1844 = true :=
  row_decoded_column integerGrams directData pair2071 pair1844 1844 pair_query1844.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair1844 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071 pair1844 47 50 38 39 0 0 0 0 0 pair_query2071.permutations pair_query1844.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2071 pair1844 2071 1844 128 1 8 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2071 pair_query1844 holo_map128 holo_dim1 holo_nums1 entry_holo1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 38 39 50 24 2 20 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3187 ordered_query2663 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 39 38 50 152 2 20 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3188 ordered_query2596 First066Data.first066_mixed_map152
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 38 39 47 152 2 23 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query3388 ordered_query2660 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 39
    38 47 24 2 23 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3389 ordered_query2593 First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2071_2071 :
    rowColumnCheck integerGrams directData pair2071 2071 = true :=
  row_decoded_column integerGrams directData pair2071 pair2071 2071 pair_query2071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair2071 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2071 pair2071 47 50 47 50 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query2071.permutations
    pair_query2071.permutations (row_hnum_of_cached_queries integerGrams directData pair2071 pair2071 2071 2071 128 1 8 8 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query2071
    pair_query2071 holo_map128 holo_dim1 holo_nums1 entry_holo1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 50 50 0 0 47 50 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3199 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 50 47 50 128 1 8 8 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query3199 ordered_query3199 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 47 50 47 128 1 18 18 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query3397 ordered_query3397 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    50 47 47 0 0 50 47 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3400 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3397 (by decide +kernel) )) scalar057_06)

theorem coefficient_2071_2089 :
    rowColumnCheck integerGrams directData pair2071 2089 = true :=
  row_decoded_column integerGrams directData pair2071 pair2089 2089 pair_query2089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair2089 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071 pair2089 47 50 48 49 0 0 0 0 0 pair_query2071.permutations pair_query2089.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2071 pair2089 2071 2089 128 1 8 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2071 pair_query2089 holo_map128 holo_dim1 holo_nums1 entry_holo1_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 48 49 50 8 1 8 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3197 ordered_query3333 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0348 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 49 48 50 136 1 8 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3198 ordered_query3266 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 48 49 47 136 1 38 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3398 ordered_query3330 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 49 48 47 8 1 38 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3399
    ordered_query3263 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1538 (by decide +kernel) )) scalar065_10)

theorem coefficient_2071_2226 :
    rowColumnCheck integerGrams directData pair2071 2226 = true :=
  row_decoded_column integerGrams directData pair2071 pair2226 2226 pair_query2226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair2226 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2071 pair2226 47 50 57 60 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2071.permutations
    pair_query2226.permutations (row_hnum_of_cached_queries integerGrams directData pair2071 pair2226 2071 2226 128 1 8 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2071
    pair_query2226 holo_map128 holo_dim1 holo_nums1 entry_holo1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 60 50 1 1 20 33 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0833 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 60 57 50 129 2 20 24 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3209 ordered_query3869 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 57 60 47 129 2 21 25 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query3407 ordered_query4067 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50
    60 57 47 1 1 23 30 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3410 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0950 (by decide +kernel) )) scalar057_01)

theorem coefficient_2071_2234 :
    rowColumnCheck integerGrams directData pair2071 2234 = true :=
  row_decoded_column integerGrams directData pair2071 pair2234 2234 pair_query2234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2071 pair2234 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2071 pair2234 47 50 58 59 0 0 0 0 0 pair_query2071.permutations pair_query2234.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2071 pair2234 2071 2234 128 1 8 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2071 pair_query2234 holo_map128 holo_dim1 holo_nums1 entry_holo1_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 58 59 50 9 2 20 26 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3207 ordered_query4003 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 59 58 50 137 2 20 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3208 ordered_query3936 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 58 59 47 137 2 23 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3408 ordered_query4000 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 59 58 47 9 2 23 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3409
    ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) )) scalar065_10)

theorem coefficient_2072_0004 :
    rowColumnCheck integerGrams directData pair2072 4 = true :=
  row_decoded_column integerGrams directData pair2072 pair0004 4 pair_query0004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0004 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2072 pair0004 47 51 0 4 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query2072.permutations
    pair_query0004.permutations (row_hnum_of_cached_queries integerGrams directData pair2072 pair0004 2072 4 4 1 8 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query2072
    pair_query0004 holo_map004 holo_dim1 holo_nums1 entry_holo1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 4 51 17 1 10 4 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query3149 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0404 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 4 0 51 21 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3153 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 4 47 21 2 17 1 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540)
    IntegerQuarticData.mixed2 ordered_query3417 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    4 0 47 17 1 14 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3421 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0560 (by decide +kernel) )) scalar057_05)

theorem coefficient_2072_0071 :
    rowColumnCheck integerGrams directData pair2072 71 = true :=
  row_decoded_column integerGrams directData pair2072 pair0071 71 pair_query0071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0071 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072
    pair0071 47 51 1 5 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2072.permutations pair_query0071.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2072 pair0071 2072 71 4 1 8 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0071 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1 5 51 25 2 10 2 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3150 ordered_query0386 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 5 1 51 29 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3154 ordered_query0118 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 51 1 5 47 29 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3418 ordered_query0382 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 5 1 47 25 2 11 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3422 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0309 (by decide +kernel) )) scalar057_04)

theorem coefficient_2072_0137 :
    rowColumnCheck integerGrams directData pair2072 137 = true :=
  row_decoded_column integerGrams directData pair2072 pair0137 137 pair_query0137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0137 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072
    pair0137 47 51 2 6 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2072.permutations pair_query0137.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2072 pair0137 2072 137 4 1 8 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0137 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2 6 51 153 2 10 2 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3151 ordered_query0453 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 6 2 51 157 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3155 ordered_query0185 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 51 2 6 47 157 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3419 ordered_query0449 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 6 2 47 153 2 11 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3423 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0309 (by decide +kernel) )) scalar057_04)

theorem coefficient_2072_0202 :
    rowColumnCheck integerGrams directData pair2072 202 = true :=
  row_decoded_column integerGrams directData pair2072 pair0202 202 pair_query0202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0202 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072
    pair0202 47 51 3 7 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2072.permutations pair_query0202.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2072 pair0202 2072 202 4 1 8 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0202 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3 7 51 145 2 10 2 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3152 ordered_query0520 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 7 3 51 149 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3156 ordered_query0252 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 51 3 7 47 149 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3420 ordered_query0516 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 7 3 47 145 2 11 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3424 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0309 (by decide +kernel) )) scalar057_04)

theorem coefficient_2072_0512 :
    rowColumnCheck integerGrams directData pair2072 512 = true :=
  row_decoded_column integerGrams directData pair2072 pair0512 512 pair_query0512.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0512 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072 pair0512 47 51 8 12 0 0 0 0 0 pair_query2072.permutations pair_query0512.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2072 pair0512 2072 512 4 1 8 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0512 holo_map004 holo_dim1 holo_nums1 entry_holo1_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8
    12 51 85 2 10 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3157 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 12 8 51 81 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3161 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8 12 47 81 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3425 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 8 47 85 2 18 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query0583 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) )) scalar065_10)

theorem coefficient_2072_0571 :
    rowColumnCheck integerGrams directData pair2072 571 = true :=
  row_decoded_column integerGrams directData pair2072 pair0571 571 pair_query0571.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0571 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072 pair0571 47 51 9 13 0 0 0 0 0 pair_query2072.permutations pair_query0571.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2072 pair0571 2072 571 4 1 8 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0571 holo_map004 holo_dim1 holo_nums1 entry_holo1_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 9
    13 51 93 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3158 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 13 9 51 89 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3162 ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 9 13 47 89 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3426 ordered_query0918 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 13 9 47 93 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3430 ordered_query0650 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2072_0629 :
    rowColumnCheck integerGrams directData pair2072 629 = true :=
  row_decoded_column integerGrams directData pair2072 pair0629 629 pair_query0629.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0629 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072 pair0629 47 51 10 14 0 0 0 0 0 pair_query2072.permutations pair_query0629.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2072 pair0629 2072 629 4 1 8 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0629 holo_map004 holo_dim1 holo_nums1 entry_holo1_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 10
    14 51 221 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3159 ordered_query0989 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 14 10 51 217 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3163 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 10 14 47 217 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3427 ordered_query0985 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 14 10 47 221 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3431 ordered_query0717
    mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2072_0686 :
    rowColumnCheck integerGrams directData pair2072 686 = true :=
  row_decoded_column integerGrams directData pair2072 pair0686 686 pair_query0686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0686 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072 pair0686 47 51 11 15 0 0 0 0 0 pair_query2072.permutations pair_query0686.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2072 pair0686 2072 686 4 1 8 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0686 holo_map004 holo_dim1 holo_nums1 entry_holo1_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 11
    15 51 213 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3160 ordered_query1056 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 15 11 51 209 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3164 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 15 47 209 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3428 ordered_query1052 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 15 11 47 213 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3432 ordered_query0784
    mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2072_0956 :
    rowColumnCheck integerGrams directData pair2072 956 = true :=
  row_decoded_column integerGrams directData pair2072 pair0956 956 pair_query0956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair0956 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072
    pair0956 47 51 16 20 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2072.permutations pair_query0956.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2072 pair0956 2072 956 4 1 8 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2072 pair_query0956 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 16 20 51 19 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3165 ordered_query1391 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 20
    16 51 23 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3169 ordered_query1123 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 16 20 47 23 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3433
    ordered_query1387 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 20 16 47 19 2 14 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3437 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2072_1198 :
    rowColumnCheck integerGrams directData pair2072 1198 = true :=
  row_decoded_column integerGrams directData pair2072 pair1198 1198 pair_query1198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1198 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072 pair1198 47 51 21 22 0 0 0 0 0 pair_query2072.permutations pair_query1198.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2072 pair1198 2072 1198 4 1 8 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1198 holo_map004 holo_dim1 holo_nums1 entry_holo1_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 21
    22 51 87 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3170 ordered_query1525 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 22 21 51 83 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3171 ordered_query1458 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 21 22 47 83 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3438 ordered_query1521 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 22 21 47 87 3 9 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3439 ordered_query1454 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_2072_1292 :
    rowColumnCheck integerGrams directData pair2072 1292 = true :=
  row_decoded_column integerGrams directData pair2072 pair1292 1292 pair_query1292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1292 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072
    pair1292 47 51 23 27 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2072.permutations pair_query1292.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2072 pair1292 2072 1292 4 1 8 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1292 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 23 27 51 51 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3172 ordered_query1860 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 27
    23 51 55 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3176 ordered_query1592 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 23 27 47 55 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3440
    ordered_query1856 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 27 23 47 51 2 14 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3444 ordered_query1588 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2072_1499 :
    rowColumnCheck integerGrams directData pair2072 1499 = true :=
  row_decoded_column integerGrams directData pair2072 pair1499 1499 pair_query1499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1499 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072 pair1499 47 51 28 29 0 0 0 0 0 pair_query2072.permutations pair_query1499.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2072 pair1499 2072 1499 4 1 8 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1499 holo_map004 holo_dim1 holo_nums1 entry_holo1_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 28
    29 51 119 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3177 ordered_query1994 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 29 28 51 115 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3178 ordered_query1927 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 28 29 47 115 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3445 ordered_query1990 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 29 28 47 119 3 9 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3446 ordered_query1923 mixed_map119
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_2072_1579 :
    rowColumnCheck integerGrams directData pair2072 1579 = true :=
  row_decoded_column integerGrams directData pair2072 pair1579 1579 pair_query1579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1579 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072
    pair1579 47 51 30 34 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2072.permutations pair_query1579.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2072 pair1579 2072 1579 4 1 8 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1579 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 30 34 51 49 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3179 ordered_query2329 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 34
    30 51 53 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3183 ordered_query2061 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 30 34 47 53 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3447 ordered_query2325 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 34
    30 47 49 2 14 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3451 ordered_query2057 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_2072_1751 :
    rowColumnCheck integerGrams directData pair2072 1751 = true :=
  row_decoded_column integerGrams directData pair2072 pair1751 1751 pair_query1751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1751 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072 pair1751 47 51 35 36 0 0 0 0 0 pair_query2072.permutations pair_query1751.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2072 pair1751 2072 1751 4 1 8 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1751 holo_map004 holo_dim1 holo_nums1 entry_holo1_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 35
    36 51 117 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3184 ordered_query2463 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 36 35 51 113 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3185 ordered_query2396 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 35 36 47 113 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3452 ordered_query2459
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 36 35 47 117 3 9 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3453 ordered_query2392 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_2072_1817 :
    rowColumnCheck integerGrams directData pair2072 1817 = true :=
  row_decoded_column integerGrams directData pair2072 pair1817 1817 pair_query1817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1817 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2072 pair1817 47 51 37 41 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2072.permutations
    pair_query1817.permutations (row_hnum_of_cached_queries integerGrams directData pair2072 pair1817 2072 1817 4 1 8 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2072
    pair_query1817 holo_map004 holo_dim1 holo_nums1 entry_holo1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 41 51 16 1 20 34 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3186 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0834 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 41 37 51 20 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3190 ordered_query2530
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 37 41 47 20 2 21 25 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3454 ordered_query2794 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 37 47 16 1 24 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3458 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0990 (by decide +kernel) )) scalar057_01)

theorem coefficient_2072_1954 :
    rowColumnCheck integerGrams directData pair2072 1954 = true :=
  row_decoded_column integerGrams directData pair2072 pair1954 1954 pair_query1954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair1954 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072 pair1954 47 51 42 43 0 0 0 0 0 pair_query2072.permutations pair_query1954.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2072 pair1954 2072 1954 4 1 8 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2072 pair_query1954 holo_map004 holo_dim1 holo_nums1 entry_holo1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42
    43 51 84 2 20 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query2932 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 43 42 51 80 2 20 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query2865 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 42 43 47 80 2 23 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3459 ordered_query2928
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 42 47 84 2 22 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3460 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) )) scalar065_10)

theorem coefficient_2072_2072 :
    rowColumnCheck integerGrams directData pair2072 2072 = true :=
  row_decoded_column integerGrams directData pair2072 pair2072 2072 pair_query2072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair2072 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2072 pair2072 47 51 47 51 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query2072.permutations
    pair_query2072.permutations (row_hnum_of_cached_queries integerGrams directData pair2072 pair2072 2072 2072 4 1 8 8 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query2072
    pair_query2072 holo_map004 holo_dim1 holo_nums1 entry_holo1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 51 51 0 0 47 51 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3200 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 51 47 51 4 1 8 8 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query3200 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 51 47 4 1 18 18 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query3464 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    51 47 47 0 0 51 47 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3468 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3464 (by decide +kernel) )) scalar057_06)

theorem coefficient_2072_2159 :
    rowColumnCheck integerGrams directData pair2072 2159 = true :=
  row_decoded_column integerGrams directData pair2072 pair2159 2159 pair_query2159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair2159 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072 pair2159 47 51 52 53 0 0 0 0 0 pair_query2072.permutations pair_query2159.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2072 pair2159 2072 2159 4 1 8 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2072 pair_query2159 holo_map004 holo_dim1 holo_nums1 entry_holo1_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52
    53 51 68 1 8 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3201 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0358 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 53 52 51 64 1 8 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3202 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 53 47 64 1 38 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3469 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1538 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 52 47 68 1 28 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3470 ordered_query3531
    mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1138 (by decide +kernel) )) scalar065_10)

theorem coefficient_2072_2227 :
    rowColumnCheck integerGrams directData pair2072 2227 = true :=
  row_decoded_column integerGrams directData pair2072 pair2227 2227 pair_query2227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair2227 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2072 pair2227 47 51 57 61 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2072.permutations
    pair_query2227.permutations (row_hnum_of_cached_queries integerGrams directData pair2072 pair2227 2072 2227 4 1 8 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2072
    pair_query2227 holo_map004 holo_dim1 holo_nums1 entry_holo1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 61 51 1 1 20 34 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0834 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 61 57 51 5 2 20 24 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3210 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 57 61 47 5 2 21 25 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query3474 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    61 57 47 1 1 24 30 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3478 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0990 (by decide +kernel) )) scalar057_01)

theorem coefficient_2072_2264 :
    rowColumnCheck integerGrams directData pair2072 2264 = true :=
  row_decoded_column integerGrams directData pair2072 pair2264 2264 pair_query2264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2072 pair2264 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2072 pair2264 47 51 62 63 0 0 0 0 0 pair_query2072.permutations pair_query2264.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2072 pair2264 2072 2264 4 1 8 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query2072 pair_query2264 holo_map004 holo_dim1 holo_nums1 entry_holo1_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 62
    63 51 69 2 20 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3211 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 63 62 51 65 2 20 26 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3212 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 62 63 47 65 2 23 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3479 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 63 62 47 69 2 22 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3480 ordered_query4201
    mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) )) scalar065_10)

theorem coefficient_2073_0008 :
    rowColumnCheck integerGrams directData pair2073 8 = true :=
  row_decoded_column integerGrams directData pair2073 pair0008 8 pair_query0008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0008 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2073 pair0008 47 52 0 8 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query2073.permutations
    pair_query0008.permutations (row_hnum_of_cached_queries integerGrams directData pair2073 pair0008 2073 8 68 1 8 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query2073
    pair_query0008 holo_map068 holo_dim1 holo_nums1 entry_holo1_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 8 52 17 1 10 5 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query3149 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0405 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 8 0 52 85 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3157 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 8 47 85 2 17 1 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540)
    IntegerQuarticData.mixed2 ordered_query3484 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    8 0 47 17 1 15 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3492 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0600 (by decide +kernel) )) scalar057_05)

theorem coefficient_2073_0075 :
    rowColumnCheck integerGrams directData pair2073 75 = true :=
  row_decoded_column integerGrams directData pair2073 pair0075 75 pair_query0075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0075 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073
    pair0075 47 52 1 9 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2073.permutations pair_query0075.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2073 pair0075 2073 75 68 1 8 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0075 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1 9 52 25 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3150 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 9 1 52 93 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3158 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 1 9 47 93 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3485 ordered_query0650 mixed_map093
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 1 47 25 2 12 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3493 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_2073_0141 :
    rowColumnCheck integerGrams directData pair2073 141 = true :=
  row_decoded_column integerGrams directData pair2073 pair0141 141 pair_query0141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0141 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073
    pair0141 47 52 2 10 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2073.permutations pair_query0141.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2073 pair0141 2073 141 68 1 8 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0141 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2 10 52 153 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3151 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 10 2 52 221 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3159 ordered_query0186 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 2 10 47 221 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3486 ordered_query0717 mixed_map221
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 2 47 153 2 12 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3494 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_2073_0206 :
    rowColumnCheck integerGrams directData pair2073 206 = true :=
  row_decoded_column integerGrams directData pair2073 pair0206 206 pair_query0206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0206 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073
    pair0206 47 52 3 11 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2073.permutations pair_query0206.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2073 pair0206 2073 206 68 1 8 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0206 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3 11 52 145 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3152 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 11 3 52 213 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3160 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 52 3 11 47 213 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3487 ordered_query0784 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 3 47 145 2 12 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3495 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_2073_0270 :
    rowColumnCheck integerGrams directData pair2073 270 = true :=
  row_decoded_column integerGrams directData pair2073 pair0270 270 pair_query0270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0270 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073 pair0270 47 52 4 12 0 0 0 0 0 pair_query2073.permutations pair_query0270.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2073 pair0270 2073 270 68 1 8 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0270 holo_map068 holo_dim1 holo_nums1 entry_holo1_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    4 12 52 21 2 10 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3153 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 12 4 52 81 2 10 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3161 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4 12 47 81 2 18 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3488 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 4 47 21 2 18 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query0315 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) )) scalar065_10)

theorem coefficient_2073_0333 :
    rowColumnCheck integerGrams directData pair2073 333 = true :=
  row_decoded_column integerGrams directData pair2073 pair0333 333 pair_query0333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0333 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073 pair0333 47 52 5 13 0 0 0 0 0 pair_query2073.permutations pair_query0333.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2073 pair0333 2073 333 68 1 8 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0333 holo_map068 holo_dim1 holo_nums1 entry_holo1_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    5 13 52 29 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3154 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 13 5 52 89 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3162 ordered_query0387 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 5 13 47 89 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3489 ordered_query0918 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 5 47 29 3 12 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3497 ordered_query0382 mixed_map029
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2073_0395 :
    rowColumnCheck integerGrams directData pair2073 395 = true :=
  row_decoded_column integerGrams directData pair2073 pair0395 395 pair_query0395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0395 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073 pair0395 47 52 6 14 0 0 0 0 0 pair_query2073.permutations pair_query0395.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2073 pair0395 2073 395 68 1 8 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0395 holo_map068 holo_dim1 holo_nums1 entry_holo1_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    6 14 52 157 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3155 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 14 6 52 217 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3163 ordered_query0454 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 14 47 217 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3490 ordered_query0985 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 14 6 47 157 3 12 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3498 ordered_query0449 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2073_0456 :
    rowColumnCheck integerGrams directData pair2073 456 = true :=
  row_decoded_column integerGrams directData pair2073 pair0456 456 pair_query0456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0456 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073 pair0456 47 52 7 15 0 0 0 0 0 pair_query2073.permutations pair_query0456.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2073 pair0456 2073 456 68 1 8 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0456 holo_map068 holo_dim1 holo_nums1 entry_holo1_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    7 15 52 149 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3156 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 15 7 52 209 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3164 ordered_query0521 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 15 47 209 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3491 ordered_query1052 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 7 47 149 3 12 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3499 ordered_query0516 mixed_map149
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_2073_0957 :
    rowColumnCheck integerGrams directData pair2073 957 = true :=
  row_decoded_column integerGrams directData pair2073 pair0957 957 pair_query0957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair0957 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073
    pair0957 47 52 16 21 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2073.permutations pair_query0957.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2073 pair0957 2073 957 68 1 8 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2073 pair_query0957 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 16 21 52 19 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3165 ordered_query1459 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 21
    16 52 87 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3170 ordered_query1124 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 16 21 47 87 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3500
    ordered_query1454 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 21 16 47 19 2 15 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3505 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2073_1152 :
    rowColumnCheck integerGrams directData pair2073 1152 = true :=
  row_decoded_column integerGrams directData pair2073 pair1152 1152 pair_query1152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073 pair1152 47 52 20 22 0 0 0 0 0 pair_query2073.permutations pair_query1152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2073 pair1152 2073 1152 68 1 8 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1152 holo_map068 holo_dim1 holo_nums1 entry_holo1_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 20 22 52 23 3 7 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3169 ordered_query1526 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 22 20 52 83 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3171 ordered_query1392 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 20 22 47 83 3 9 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3504 ordered_query1521 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 22 20 47 23 3 9 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3506 ordered_query1387 mixed_map023
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_2073_1293 :
    rowColumnCheck integerGrams directData pair2073 1293 = true :=
  row_decoded_column integerGrams directData pair2073 pair1293 1293 pair_query1293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1293 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073
    pair1293 47 52 23 28 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2073.permutations pair_query1293.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2073 pair1293 2073 1293 68 1 8 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1293 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 23 28 52 51 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3172 ordered_query1928 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 28
    23 52 119 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3177 ordered_query1593 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 23 28 47 119 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3507
    ordered_query1923 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 28 23 47 51 2 15 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3512 ordered_query1588 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2073_1460 :
    rowColumnCheck integerGrams directData pair2073 1460 = true :=
  row_decoded_column integerGrams directData pair2073 pair1460 1460 pair_query1460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1460 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073 pair1460 47 52 27 29 0 0 0 0 0 pair_query2073.permutations pair_query1460.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2073 pair1460 2073 1460 68 1 8 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1460 holo_map068 holo_dim1 holo_nums1 entry_holo1_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 27 29 52 55 3 7 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3176 ordered_query1995 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 29 27 52 115 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3178 ordered_query1861 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 27 29 47 115 3 9 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3511 ordered_query1990 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 29 27 47 55 3 9 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3513 ordered_query1856 mixed_map055
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_2073_1580 :
    rowColumnCheck integerGrams directData pair2073 1580 = true :=
  row_decoded_column integerGrams directData pair2073 pair1580 1580 pair_query1580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1580 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073
    pair1580 47 52 30 35 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query2073.permutations pair_query1580.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2073 pair1580 2073 1580 68 1 8 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1580 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 30 35 52 49 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query3179 ordered_query2397 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 35
    30 52 117 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query3184 ordered_query2062 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 30 35 47 117 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query3514 ordered_query2392 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 35
    30 47 49 2 15 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3519 ordered_query2057 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_2073_1719 :
    rowColumnCheck integerGrams directData pair2073 1719 = true :=
  row_decoded_column integerGrams directData pair2073 pair1719 1719 pair_query1719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1719 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073 pair1719 47 52 34 36 0 0 0 0 0 pair_query2073.permutations pair_query1719.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2073 pair1719 2073 1719 68 1 8 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1719 holo_map068 holo_dim1 holo_nums1 entry_holo1_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 34 36 52 53 3 7 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3183 ordered_query2464 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 36 34 52 113 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3185 ordered_query2330 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 34 36 47 113 3 9 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3518 ordered_query2459
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 36 34 47 53 3 9 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3520 ordered_query2325 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_2073_1818 :
    rowColumnCheck integerGrams directData pair2073 1818 = true :=
  row_decoded_column integerGrams directData pair2073 pair1818 1818 pair_query1818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1818 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2073 pair1818 47 52 37 42 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2073.permutations
    pair_query1818.permutations (row_hnum_of_cached_queries integerGrams directData pair2073 pair1818 2073 1818 68 1 8 7 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2073
    pair_query1818 holo_map068 holo_dim1 holo_nums1 entry_holo1_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 42 52 16 1 20 35 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3186 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0835 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 42 37 52 84 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3191 ordered_query2531
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37 42 47 84 2 21 25 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3521 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 42 37 47 16 1 25 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3526 ordered_query2526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1030 (by decide +kernel) )) scalar057_01)

theorem coefficient_2073_1929 :
    rowColumnCheck integerGrams directData pair2073 1929 = true :=
  row_decoded_column integerGrams directData pair2073 pair1929 1929 pair_query1929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair1929 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073 pair1929 47 52 41 43 0 0 0 0 0 pair_query2073.permutations pair_query1929.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2073 pair1929 2073 1929 68 1 8 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2073 pair_query1929 holo_map068 holo_dim1 holo_nums1 entry_holo1_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 41 43 52 20 2 20 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 43 41 52 80 2 20 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3192 ordered_query2799 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 41 43 47 80 2 22 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query3525 ordered_query2928 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43
    41 47 20 2 22 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3527 ordered_query2794 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_2073_2073 :
    rowColumnCheck integerGrams directData pair2073 2073 = true :=
  row_decoded_column integerGrams directData pair2073 pair2073 2073 pair_query2073.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair2073 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2073 pair2073 47 52 47 52 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query2073.permutations
    pair_query2073.permutations (row_hnum_of_cached_queries integerGrams directData pair2073 pair2073 2073 2073 68 1 8 8 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query2073
    pair_query2073 holo_map068 holo_dim1 holo_nums1 entry_holo1_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 52 52 0 0 47 52 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query3196 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3201 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 52 47 52 68 1 8 8 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query3201 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0328 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 52 47 68 1 18 18 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query3531 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0738 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    52 47 47 0 0 52 47 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3536 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3531 (by decide +kernel) )) scalar057_06)

theorem coefficient_2073_2144 :
    rowColumnCheck integerGrams directData pair2073 2144 = true :=
  row_decoded_column integerGrams directData pair2073 pair2144 2144 pair_query2144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair2144 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073 pair2144 47 52 51 53 0 0 0 0 0 pair_query2073.permutations pair_query2144.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2073 pair2144 2073 2144 68 1 8 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2073 pair_query2144 holo_map068 holo_dim1 holo_nums1 entry_holo1_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 51 53 52 4 1 8 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0358 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 53 51 52 64 1 8 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3202 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0358 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 53 47 64 1 28 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3535 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 51 47 4 1 28 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3537 ordered_query3464 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1138 (by decide +kernel) )) scalar065_10)

theorem coefficient_2073_2228 :
    rowColumnCheck integerGrams directData pair2073 2228 = true :=
  row_decoded_column integerGrams directData pair2073 pair2228 2228 pair_query2228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair2228 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2073 pair2228 47 52 57 62 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query2073.permutations
    pair_query2228.permutations (row_hnum_of_cached_queries integerGrams directData pair2073 pair2228 2073 2228 68 1 8 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query2073
    pair_query2228 holo_map068 holo_dim1 holo_nums1 entry_holo1_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 62 52 1 1 20 35 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query3206 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0835 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 47 62 57 52 69 2 20 24 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query3211 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 57 62 47 69 2 21 25 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query3541 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    62 57 47 1 1 25 30 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query3546 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1030 (by decide +kernel) )) scalar057_01)

theorem coefficient_2073_2259 :
    rowColumnCheck integerGrams directData pair2073 2259 = true :=
  row_decoded_column integerGrams directData pair2073 pair2259 2259 pair_query2259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2073 pair2259 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2073 pair2259 47 52 61 63 0 0 0 0 0 pair_query2073.permutations pair_query2259.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2073 pair2259 2073 2259 68 1 8 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query2073 pair_query2259 holo_map068 holo_dim1 holo_nums1 entry_holo1_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    47 61 63 52 5 2 20 27 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3210 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 63 61 52 65 2 20 27 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3212 ordered_query4139 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0587 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 61 63 47 65 2 22 25 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3545 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 63 61 47 5 2 22 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3547 ordered_query4134 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
