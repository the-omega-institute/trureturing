/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First030/ColumnBatches/Batch001.coefficient_1577_0327
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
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

theorem coefficient_1577_0327 :
    rowColumnCheck integerGrams directData pair1577 327 = true :=
  row_decoded_column integerGrams directData pair1577 pair0327 327 pair_query0327.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0327 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577 pair0327 30 32 5 7 0 0 0 0 0 pair_query1577.permutations pair_query0327.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1577 pair0327 1577 327 136 1 6 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0327 holo_map136 holo_dim1 holo_nums1 entry_holo1_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 5 7 32 44 3 7 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2015 ordered_query0501 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 7 5 32 164 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2017 ordered_query0367 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 5 7 30 164 3 9 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2149 ordered_query0499 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 7 5 30 44 3 9 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2151 ordered_query0365 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_1577_0510 :
    rowColumnCheck integerGrams directData pair1577 510 = true :=
  row_decoded_column integerGrams directData pair1577 pair0510 510 pair_query0510.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0510 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577
    pair0510 30 32 8 10 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1577.permutations pair_query0510.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1577 pair0510 1577 510 136 1 6 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0510 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8 10 32 100 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2018 ordered_query0702 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 10
    8 32 236 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2020 ordered_query0568 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 8 10 30 236 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2152
    ordered_query0700 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 10 8 30 100 2 12 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2154 ordered_query0566 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_1577_0569 :
    rowColumnCheck integerGrams directData pair1577 569 = true :=
  row_decoded_column integerGrams directData pair1577 pair0569 569 pair_query0569.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0569 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577 pair0569 30 32 9 11 0 0 0 0 0 pair_query1577.permutations pair_query0569.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1577 pair0569 1577 569 136 1 6 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0569 holo_map136 holo_dim1 holo_nums1 entry_holo1_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 9 11 32 108 3 7 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2019 ordered_query0769 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 11 9 32 228 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2021 ordered_query0635 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 9 11 30 228 3 9 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2153 ordered_query0767 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 11 9 30 108 3 9 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2155 ordered_query0633 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_1577_0740 :
    rowColumnCheck integerGrams directData pair1577 740 = true :=
  row_decoded_column integerGrams directData pair1577 pair0740 740 pair_query0740.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0740 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577
    pair0740 30 32 12 14 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1577.permutations pair_query0740.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1577 pair0740 1577 740 136 1 6 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0740 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 14 32 96 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2022 ordered_query0970 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 14
    12 32 232 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2024 ordered_query0836 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 12 14 30 232 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2156
    ordered_query0968 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 14 12 30 96 2 12 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2158 ordered_query0834 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_1577_0795 :
    rowColumnCheck integerGrams directData pair1577 795 = true :=
  row_decoded_column integerGrams directData pair1577 pair0795 795 pair_query0795.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0795 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577 pair0795 30 32 13 15 0 0 0 0 0 pair_query1577.permutations pair_query0795.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1577 pair0795 1577 795 136 1 6 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1577 pair_query0795 holo_map136 holo_dim1 holo_nums1 entry_holo1_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 13 15 32 104 3 7 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2023 ordered_query1037 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0130 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 15 13 32 224 3 7 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2025 ordered_query0903 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 13 15 30 224 3 9 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2157 ordered_query1035 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 15 13 30 104 3 9 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2159 ordered_query0901 mixed_map104
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_1577_0954 :
    rowColumnCheck integerGrams directData pair1577 954 = true :=
  row_decoded_column integerGrams directData pair1577 pair0954 954 pair_query0954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair0954 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1577 pair0954 30 32 16 18 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1577.permutations
    pair_query0954.permutations (row_hnum_of_cached_queries integerGrams directData pair1577 pair0954 1577 954 136 1 6 4 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1577
    pair_query0954 holo_map136 holo_dim1 holo_nums1 entry_holo1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 18 32 34 1 30 22 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2026 ordered_query1238 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1222 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 18 16 32 170 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2028 ordered_query1104 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 16 18 30 170 2 25 21 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2160 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 18 16 30 34 1 32 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2162 ordered_query1102
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1300 (by decide +kernel) )) scalar057_01)

theorem coefficient_1577_1005 :
    rowColumnCheck integerGrams directData pair1577 1005 = true :=
  row_decoded_column integerGrams directData pair1577 pair1005 1005 pair_query1005.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1005 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577 pair1005 30 32 17 19 0 0 0 0 0 pair_query1577.permutations pair_query1005.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1577 pair1005 1577 1005 136 1 6 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1577 pair_query1005 holo_map136 holo_dim1 holo_nums1 entry_holo1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 17 19 32 42 2 24 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2027 ordered_query1305 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 19 17 32 162 2 24 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2029 ordered_query1171 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 17 19 30 162 2 26 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2161 ordered_query1303 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 19 17 30 42 2 26 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query2163 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_1577_1290 :
    rowColumnCheck integerGrams directData pair1577 1290 = true :=
  row_decoded_column integerGrams directData pair1577 pair1290 1290 pair_query1290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1290 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1577 pair1290 30 32 23 25 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1577.permutations
    pair_query1290.permutations (row_hnum_of_cached_queries integerGrams directData pair1577 pair1290 1577 1290 136 1 6 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1577
    pair_query1290 holo_map136 holo_dim1 holo_nums1 entry_holo1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 25 32 2 1 30 22 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query1707 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1222 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 25 23 32 138 2 24 20 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2035 ordered_query1573 mixed_map138 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 23 25 30 138 2 25 21 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query2167 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    25 23 30 2 1 32 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2169 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1300 (by decide +kernel) )) scalar057_01)

theorem coefficient_1577_1334 :
    rowColumnCheck integerGrams directData pair1577 1334 = true :=
  row_decoded_column integerGrams directData pair1577 pair1334 1334 pair_query1334.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1334 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577 pair1334 30 32 24 26 0 0 0 0 0 pair_query1577.permutations pair_query1334.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1577 pair1334 1577 1334 136 1 6 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1577 pair_query1334 holo_map136 holo_dim1 holo_nums1 entry_holo1_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 24 26 32 10 2 24 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2034 ordered_query1774 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 26 24 32 130 2 24 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2036 ordered_query1640 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 24 26 30 130 2 26 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2168 ordered_query1772 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 26 24 30 10 2 26 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2170
    ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_1577_1577 :
    rowColumnCheck integerGrams directData pair1577 1577 = true :=
  row_decoded_column integerGrams directData pair1577 pair1577 1577 pair_query1577.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1577 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1577 pair1577 30 32 30 32 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query1577.permutations
    pair_query1577.permutations (row_hnum_of_cached_queries integerGrams directData pair1577 pair1577 1577 1577 136 1 6 6 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query1577
    pair_query1577 holo_map136 holo_dim1 holo_nums1 entry_holo1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 32 32 0 0 30 32 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2042 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 32 30 32 136 1 6 6 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query2042 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 32 30 136 1 16 16 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query2174 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    32 30 30 0 0 32 30 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2176 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2174 (by decide +kernel) )) scalar057_06)

theorem coefficient_1577_1614 :
    rowColumnCheck integerGrams directData pair1577 1614 = true :=
  row_decoded_column integerGrams directData pair1577 pair1614 1614 pair_query1614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1614 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577 pair1614 30 32 31 33 0 0 0 0 0 pair_query1577.permutations pair_query1614.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1577 pair1614 1577 1614 136 1 6 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1577 pair_query1614 holo_map136 holo_dim1 holo_nums1 entry_holo1_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 31 33 32 8 1 6 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0276 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 33 31 32 128 1 6 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2043 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31 33 30 128 1 26 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2175 ordered_query2241 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 31 30 8 1 26 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2177
    ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1056 (by decide +kernel) )) scalar065_10)

theorem coefficient_1577_1815 :
    rowColumnCheck integerGrams directData pair1577 1815 = true :=
  row_decoded_column integerGrams directData pair1577 pair1815 1815 pair_query1815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1815 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577
    pair1815 30 32 37 39 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1577.permutations pair_query1815.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1577 pair1815 1577 1815 136 1 6 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1577 pair_query1815 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 37 39 32 33 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2047 ordered_query2645 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 39
    37 32 169 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2049 ordered_query2511 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 37 39 30 169 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2181 ordered_query2643 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 39
    37 30 33 2 3 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2183 ordered_query2509 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_1577_1845 :
    rowColumnCheck integerGrams directData pair1577 1845 = true :=
  row_decoded_column integerGrams directData pair1577 pair1845 1845 pair_query1845.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair1845 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577 pair1845 30 32 38 40 0 0 0 0 0 pair_query1577.permutations pair_query1845.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1577 pair1845 1577 1845 136 1 6 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1577 pair_query1845 holo_map136 holo_dim1 holo_nums1 entry_holo1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 38 40 32 41 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2048 ordered_query2712 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 40 38 32 161 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2050 ordered_query2578 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 38 40 30 161 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2182 ordered_query2710
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 40 38 30 41 3 3 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2184 ordered_query2576 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_1577_2070 :
    rowColumnCheck integerGrams directData pair1577 2070 = true :=
  row_decoded_column integerGrams directData pair1577 pair2070 2070 pair_query2070.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair2070 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577
    pair2070 30 32 47 49 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1577.permutations pair_query2070.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1577 pair2070 1577 2070 136 1 6 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1577 pair_query2070 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 47 49 32 49 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2057 ordered_query3315 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 49
    47 32 185 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2059 ordered_query3181 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 47 49 30 185 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2191 ordered_query3313 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 49
    47 30 49 2 3 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2193 ordered_query3179 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_1577_2090 :
    rowColumnCheck integerGrams directData pair1577 2090 = true :=
  row_decoded_column integerGrams directData pair1577 pair2090 2090 pair_query2090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair2090 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577 pair2090 30 32 48 50 0 0 0 0 0 pair_query1577.permutations pair_query2090.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1577 pair2090 1577 2090 136 1 6 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1577 pair_query2090 holo_map136 holo_dim1 holo_nums1 entry_holo1_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 48 50 32 57 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2058 ordered_query3382 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 50 48 32 177 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2060 ordered_query3248 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 48 50 30 177 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2192 ordered_query3380
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 50 48 30 57 3 3 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2194 ordered_query3246 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_1577_2225 :
    rowColumnCheck integerGrams directData pair1577 2225 = true :=
  row_decoded_column integerGrams directData pair1577 pair2225 2225 pair_query2225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair2225 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577
    pair2225 30 32 57 59 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1577.permutations pair_query2225.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1577 pair2225 1577 2225 136 1 6 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1577 pair_query2225 holo_map136
    holo_dim1 holo_nums1 entry_holo1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 57 59 32 48 2 1 12 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2067 ordered_query3985 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 59
    57 32 184 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2069 ordered_query3851 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 57 59 30 184 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2201 ordered_query3983 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 59
    57 30 48 2 3 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2203 ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0094 (by decide +kernel) )) scalar057_04)

theorem coefficient_1577_2235 :
    rowColumnCheck integerGrams directData pair1577 2235 = true :=
  row_decoded_column integerGrams directData pair1577 pair2235 2235 pair_query2235.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1577 pair2235 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1577 pair2235 30 32 58 60 0 0 0 0 0 pair_query1577.permutations pair_query2235.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1577 pair2235 1577 2235 136 1 6 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1577 pair_query2235 holo_map136 holo_dim1 holo_nums1 entry_holo1_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 58 60 32 56 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2068 ordered_query4052 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 60 58 32 176 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2070 ordered_query3918 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 58 60 30 176 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2202 ordered_query4050
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 60 58 30 56 3 3 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2204 ordered_query3916 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_1578_0003 :
    rowColumnCheck integerGrams directData pair1578 3 = true :=
  row_decoded_column integerGrams directData pair1578 pair0003 3 pair_query0003.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair0003 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1578 pair0003 30 33 0 3 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query1578.permutations
    pair_query0003.permutations (row_hnum_of_cached_queries integerGrams directData pair1578 pair0003 1578 3 128 1 6 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query1578
    pair_query0003 holo_map128 holo_dim1 holo_nums1 entry_holo1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 3 33 32 1 10 3 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query2010 ordered_query0234 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0403 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 3 0 33 160 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2013 ordered_query0033 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 0 3 30 160 2 17 1 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2211 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 3 0 30 32 1 13 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2214 ordered_query0030
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0520 (by decide +kernel) )) scalar057_05)

theorem coefficient_1578_0068 :
    rowColumnCheck integerGrams directData pair1578 68 = true :=
  row_decoded_column integerGrams directData pair1578 pair0068 68 pair_query0068.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair0068 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578 pair0068 30 33 1 2 0 0 0 0 0 pair_query1578.permutations pair_query0068.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1578 pair0068 1578 68 128 1 6 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1578 pair_query0068 holo_map128 holo_dim1 holo_nums1 entry_holo1_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    1 2 33 40 2 10 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2011 ordered_query0167 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 2 1 33 168 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2012 ordered_query0100 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 1 2 30 168 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2212 ordered_query0164
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 2 1 30 40 2 19 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2213 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) )) scalar065_10)

theorem coefficient_1578_0265 :
    rowColumnCheck integerGrams directData pair1578 265 = true :=
  row_decoded_column integerGrams directData pair1578 pair0265 265 pair_query0265.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair0265 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578
    pair0265 30 33 4 7 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1578.permutations pair_query0265.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1578 pair0265 1578 265 128 1 6 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1578 pair_query0265 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 4 7 33 36 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2014 ordered_query0502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 7 4
    33 164 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2017 ordered_query0301 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0127
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 4 7 30 164 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2215 ordered_query0499 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 7 4 30 36 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2218 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) ))
    scalar057_04)

theorem coefficient_1578_0326 :
    rowColumnCheck integerGrams directData pair1578 326 = true :=
  row_decoded_column integerGrams directData pair1578 pair0326 326 pair_query0326.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair0326 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578 pair0326 30 33 5 6 0 0 0 0 0 pair_query1578.permutations pair_query0326.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1578 pair0326 1578 326 128 1 6 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1578 pair_query0326 holo_map128 holo_dim1 holo_nums1 entry_holo1_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 5 6 33 44 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2015 ordered_query0435 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 6 5 33 172 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2016 ordered_query0368 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 5 6 30 172 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2216 ordered_query0432 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 6 5 30 44 3 10 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2217 ordered_query0365 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_1578_0511 :
    rowColumnCheck integerGrams directData pair1578 511 = true :=
  row_decoded_column integerGrams directData pair1578 pair0511 511 pair_query0511.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair0511 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578
    pair0511 30 33 8 11 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1578.permutations pair_query0511.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1578 pair0511 1578 511 128 1 6 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1578 pair_query0511 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8 11 33 100 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2018 ordered_query0770 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 11
    8 33 228 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2021 ordered_query0569 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 8 11 30 228 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2219
    ordered_query0767 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 11 8 30 100 2 13 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2222 ordered_query0566 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_1578_0568 :
    rowColumnCheck integerGrams directData pair1578 568 = true :=
  row_decoded_column integerGrams directData pair1578 pair0568 568 pair_query0568.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair0568 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578 pair0568 30 33 9 10 0 0 0 0 0 pair_query1578.permutations pair_query0568.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1578 pair0568 1578 568 128 1 6 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1578 pair_query0568 holo_map128 holo_dim1 holo_nums1 entry_holo1_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 9 10 33 108 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2019 ordered_query0703 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 10 9 33 236 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2020 ordered_query0636 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 9 10 30 236 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2220 ordered_query0700 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 10 9 30 108 3 10 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2221 ordered_query0633 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_1578_0741 :
    rowColumnCheck integerGrams directData pair1578 741 = true :=
  row_decoded_column integerGrams directData pair1578 pair0741 741 pair_query0741.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair0741 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578
    pair0741 30 33 12 15 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1578.permutations pair_query0741.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1578 pair0741 1578 741 128 1 6 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1578 pair_query0741 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 15 33 96 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2022 ordered_query1038 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 15
    12 33 224 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2025 ordered_query0837 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 12 15 30 224 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2223
    ordered_query1035 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 12 30 96 2 13 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2226 ordered_query0834 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_1578_0794 :
    rowColumnCheck integerGrams directData pair1578 794 = true :=
  row_decoded_column integerGrams directData pair1578 pair0794 794 pair_query0794.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair0794 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578 pair0794 30 33 13 14 0 0 0 0 0 pair_query1578.permutations pair_query0794.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1578 pair0794 1578 794 128 1 6 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1578 pair_query0794 holo_map128 holo_dim1 holo_nums1 entry_holo1_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 13 14 33 104 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2023 ordered_query0971 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 14 13 33 232 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2024 ordered_query0904 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 13 14 30 232 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2224 ordered_query0968 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 14 13 30 104 3 10 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2225 ordered_query0901 mixed_map104
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_1578_0955 :
    rowColumnCheck integerGrams directData pair1578 955 = true :=
  row_decoded_column integerGrams directData pair1578 pair0955 955 pair_query0955.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair0955 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1578 pair0955 30 33 16 19 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1578.permutations
    pair_query0955.permutations (row_hnum_of_cached_queries integerGrams directData pair1578 pair0955 1578 955 128 1 6 4 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1578
    pair_query0955 holo_map128 holo_dim1 holo_nums1 entry_holo1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 19 33 34 1 30 23 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2026 ordered_query1306 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1223 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 19 16 33 162 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2029 ordered_query1105 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 16 19 30 162 2 25 21 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2227 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 33 19 16 30 34 1 33 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2230 ordered_query1102
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1340 (by decide +kernel) )) scalar057_01)

theorem coefficient_1578_1004 :
    rowColumnCheck integerGrams directData pair1578 1004 = true :=
  row_decoded_column integerGrams directData pair1578 pair1004 1004 pair_query1004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair1004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578 pair1004 30 33 17 18 0 0 0 0 0 pair_query1578.permutations pair_query1004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1578 pair1004 1578 1004 128 1 6 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1578 pair_query1004 holo_map128 holo_dim1 holo_nums1 entry_holo1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 17 18 33 42 2 24 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2027 ordered_query1239 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 18 17 33 170 2 24 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2028 ordered_query1172 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 17 18 30 170 2 27 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2228 ordered_query1236 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 18 17 30 42 2 27 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query2229 ordered_query1169 mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) )) scalar065_10)

theorem coefficient_1578_1291 :
    rowColumnCheck integerGrams directData pair1578 1291 = true :=
  row_decoded_column integerGrams directData pair1578 pair1291 1291 pair_query1291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair1291 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1578 pair1291 30 33 23 26 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1578.permutations
    pair_query1291.permutations (row_hnum_of_cached_queries integerGrams directData pair1578 pair1291 1578 1291 128 1 6 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1578
    pair_query1291 holo_map128 holo_dim1 holo_nums1 entry_holo1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 26 33 2 1 30 23 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query1775 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1223 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 26 23 33 130 2 24 20 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2036 ordered_query1574 mixed_map130 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 23 26 30 130 2 25 21 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query2234 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    26 23 30 2 1 33 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2237 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1340 (by decide +kernel) )) scalar057_01)

theorem coefficient_1578_1333 :
    rowColumnCheck integerGrams directData pair1578 1333 = true :=
  row_decoded_column integerGrams directData pair1578 pair1333 1333 pair_query1333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair1333 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578 pair1333 30 33 24 25 0 0 0 0 0 pair_query1578.permutations pair_query1333.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1578 pair1333 1578 1333 128 1 6 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1578 pair_query1333 holo_map128 holo_dim1 holo_nums1 entry_holo1_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 24 25 33 10 2 24 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2034 ordered_query1708 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 25 24 33 138 2 24 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2035 ordered_query1641 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 24 25 30 138 2 27 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2235 ordered_query1705 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 25 24 30 10 2 27 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2236
    ordered_query1638 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) )) scalar065_10)

theorem coefficient_1578_1578 :
    rowColumnCheck integerGrams directData pair1578 1578 = true :=
  row_decoded_column integerGrams directData pair1578 pair1578 1578 pair_query1578.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair1578 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1578 pair1578 30 33 30 33 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query1578.permutations
    pair_query1578.permutations (row_hnum_of_cached_queries integerGrams directData pair1578 pair1578 1578 1578 128 1 6 6 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query1578
    pair_query1578 holo_map128 holo_dim1 holo_nums1 entry_holo1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 33 33 0 0 30 33 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2043 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 33 30 33 128 1 6 6 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query2043 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 33 30 128 1 16 16 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query2241 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    33 30 30 0 0 33 30 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2244 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2241 (by decide +kernel) )) scalar057_06)

theorem coefficient_1578_1613 :
    rowColumnCheck integerGrams directData pair1578 1613 = true :=
  row_decoded_column integerGrams directData pair1578 pair1613 1613 pair_query1613.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair1613 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578 pair1613 30 33 31 32 0 0 0 0 0 pair_query1578.permutations pair_query1613.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1578 pair1613 1578 1613 128 1 6 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1578 pair_query1613 holo_map128 holo_dim1 holo_nums1 entry_holo1_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 31 32 33 8 1 6 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0266 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 32 31 33 136 1 6 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2042 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 31 32 30 136 1 36 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2242 ordered_query2174 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 31 30 8 1 36 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2243
    ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1456 (by decide +kernel) )) scalar065_10)

theorem coefficient_1578_1816 :
    rowColumnCheck integerGrams directData pair1578 1816 = true :=
  row_decoded_column integerGrams directData pair1578 pair1816 1816 pair_query1816.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair1816 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578
    pair1816 30 33 37 40 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1578.permutations pair_query1816.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1578 pair1816 1578 1816 128 1 6 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1578 pair_query1816 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 37 40 33 33 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2047 ordered_query2713 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 40
    37 33 161 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2050 ordered_query2512 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 37 40 30 161 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2248 ordered_query2710 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 40
    37 30 33 2 4 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2251 ordered_query2509 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_1578_1844 :
    rowColumnCheck integerGrams directData pair1578 1844 = true :=
  row_decoded_column integerGrams directData pair1578 pair1844 1844 pair_query1844.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair1844 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578 pair1844 30 33 38 39 0 0 0 0 0 pair_query1578.permutations pair_query1844.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1578 pair1844 1578 1844 128 1 6 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1578 pair_query1844 holo_map128 holo_dim1 holo_nums1 entry_holo1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 38 39 33 41 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2048 ordered_query2646 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 39 38 33 169 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2049 ordered_query2579 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 38 39 30 169 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2249 ordered_query2643
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 39 38 30 41 3 4 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2250 ordered_query2576 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_1578_2071 :
    rowColumnCheck integerGrams directData pair1578 2071 = true :=
  row_decoded_column integerGrams directData pair1578 pair2071 2071 pair_query2071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair2071 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578
    pair2071 30 33 47 50 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1578.permutations pair_query2071.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1578 pair2071 1578 2071 128 1 6 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1578 pair_query2071 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 47 50 33 49 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2057 ordered_query3383 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 50
    47 33 177 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2060 ordered_query3182 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 47 50 30 177 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2258 ordered_query3380 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 50
    47 30 49 2 4 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2261 ordered_query3179 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_1578_2089 :
    rowColumnCheck integerGrams directData pair1578 2089 = true :=
  row_decoded_column integerGrams directData pair1578 pair2089 2089 pair_query2089.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair2089 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578 pair2089 30 33 48 49 0 0 0 0 0 pair_query1578.permutations pair_query2089.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1578 pair2089 1578 2089 128 1 6 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1578 pair_query2089 holo_map128 holo_dim1 holo_nums1 entry_holo1_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 48 49 33 57 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2058 ordered_query3316 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 49 48 33 185 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2059 ordered_query3249 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 48 49 30 185 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2259 ordered_query3313
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 49 48 30 57 3 4 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2260 ordered_query3246 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_1578_2226 :
    rowColumnCheck integerGrams directData pair1578 2226 = true :=
  row_decoded_column integerGrams directData pair1578 pair2226 2226 pair_query2226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair2226 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578
    pair2226 30 33 57 60 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1578.permutations pair_query2226.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1578 pair2226 1578 2226 128 1 6 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1578 pair_query2226 holo_map128
    holo_dim1 holo_nums1 entry_holo1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 57 60 33 48 2 1 13 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2067 ordered_query4053 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 60
    57 33 176 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2070 ordered_query3852 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 57 60 30 176 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2268 ordered_query4050 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 60
    57 30 48 2 4 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2271 ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0122 (by decide +kernel) )) scalar057_04)

theorem coefficient_1578_2234 :
    rowColumnCheck integerGrams directData pair1578 2234 = true :=
  row_decoded_column integerGrams directData pair1578 pair2234 2234 pair_query2234.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1578 pair2234 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1578 pair2234 30 33 58 59 0 0 0 0 0 pair_query1578.permutations pair_query2234.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1578 pair2234 1578 2234 128 1 6 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1578 pair_query2234 holo_map128 holo_dim1 holo_nums1 entry_holo1_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 58 59 33 56 3 1 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2068 ordered_query3986 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 59 58 33 184 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2069 ordered_query3919 First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 58 59 30 184 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2269 ordered_query3983
    First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 59 58 30 56 3 4 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2270 ordered_query3916 First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) )) scalar065_10)

theorem coefficient_1579_0004 :
    rowColumnCheck integerGrams directData pair1579 4 = true :=
  row_decoded_column integerGrams directData pair1579 pair0004 4 pair_query0004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0004 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1579 pair0004 30 34 0 4 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query1579.permutations
    pair_query0004.permutations (row_hnum_of_cached_queries integerGrams directData pair1579 pair0004 1579 4 4 1 6 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query1579
    pair_query0004 holo_map004 holo_dim1 holo_nums1 entry_holo1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 4 34 32 1 10 4 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query2010 ordered_query0302 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0404 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 4 0 34 36 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2014 ordered_query0034 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 0 4 30 36 2 17 1 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2278 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 4 0 30 32 1 14 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2282 ordered_query0030
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0560 (by decide +kernel) )) scalar057_05)

theorem coefficient_1579_0071 :
    rowColumnCheck integerGrams directData pair1579 71 = true :=
  row_decoded_column integerGrams directData pair1579 pair0071 71 pair_query0071.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0071 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579
    pair0071 30 34 1 5 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1579.permutations pair_query0071.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1579 pair0071 1579 71 4 1 6 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1579 pair_query0071 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 1 5 34 40 2 10 2 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2011 ordered_query0369 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 5 1
    34 44 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2015 ordered_query0101 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 1 5 30 44 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2279 ordered_query0365 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 5 1 30 40 2 11 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2283 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0309 (by decide +kernel) ))
    scalar057_04)

theorem coefficient_1579_0137 :
    rowColumnCheck integerGrams directData pair1579 137 = true :=
  row_decoded_column integerGrams directData pair1579 pair0137 137 pair_query0137.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0137 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579
    pair0137 30 34 2 6 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1579.permutations pair_query0137.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1579 pair0137 1579 137 4 1 6 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1579 pair_query0137 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 6 34 168 2 10 2 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2012 ordered_query0436 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 6 2
    34 172 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2016 ordered_query0168 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 2 6 30 172 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2280 ordered_query0432 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 6 2 30 168 2 11 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2284 ordered_query0164 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0309 (by decide +kernel) ))
    scalar057_04)

theorem coefficient_1579_0202 :
    rowColumnCheck integerGrams directData pair1579 202 = true :=
  row_decoded_column integerGrams directData pair1579 pair0202 202 pair_query0202.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0202 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579
    pair0202 30 34 3 7 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1579.permutations pair_query0202.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1579 pair0202 1579 202 4 1 6 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1579 pair_query0202 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 7 34 160 2 10 2 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2013 ordered_query0503 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 7 3
    34 164 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2017 ordered_query0235 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 3 7 30 164 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2281 ordered_query0499 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 7 3 30 160 2 11 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2285 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0309 (by decide +kernel) ))
    scalar057_04)

theorem coefficient_1579_0512 :
    rowColumnCheck integerGrams directData pair1579 512 = true :=
  row_decoded_column integerGrams directData pair1579 pair0512 512 pair_query0512.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0512 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579 pair0512 30 34 8 12 0 0 0 0 0 pair_query1579.permutations pair_query0512.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1579 pair0512 1579 512 4 1 6 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1579 pair_query0512 holo_map004 holo_dim1 holo_nums1 entry_holo1_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 8
    12 34 100 2 10 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2018 ordered_query0838 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 12 8 34 96 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2022 ordered_query0570 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 8 12 30 96 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2286 ordered_query0834
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 12 8 30 100 2 18 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2290 ordered_query0566 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) )) scalar065_10)

theorem coefficient_1579_0571 :
    rowColumnCheck integerGrams directData pair1579 571 = true :=
  row_decoded_column integerGrams directData pair1579 pair0571 571 pair_query0571.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0571 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579 pair0571 30 34 9 13 0 0 0 0 0 pair_query1579.permutations pair_query0571.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1579 pair0571 1579 571 4 1 6 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1579 pair_query0571 holo_map004 holo_dim1 holo_nums1 entry_holo1_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 9
    13 34 108 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2019 ordered_query0905 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 13 9 34 104 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2023 ordered_query0637 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 9 13 30 104 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2287 ordered_query0901 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 13 9 30 108 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2291 ordered_query0633 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1579_0629 :
    rowColumnCheck integerGrams directData pair1579 629 = true :=
  row_decoded_column integerGrams directData pair1579 pair0629 629 pair_query0629.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0629 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579 pair0629 30 34 10 14 0 0 0 0 0 pair_query1579.permutations pair_query0629.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1579 pair0629 1579 629 4 1 6 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1579 pair_query0629 holo_map004 holo_dim1 holo_nums1 entry_holo1_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 10
    14 34 236 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2020 ordered_query0972 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 14 10 34 232 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2024 ordered_query0704 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 10 14 30 232 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2288 ordered_query0968 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 14 10 30 236 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2292 ordered_query0700
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1579_0686 :
    rowColumnCheck integerGrams directData pair1579 686 = true :=
  row_decoded_column integerGrams directData pair1579 pair0686 686 pair_query0686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0686 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579 pair0686 30 34 11 15 0 0 0 0 0 pair_query1579.permutations pair_query0686.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1579 pair0686 1579 686 4 1 6 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1579 pair_query0686 holo_map004 holo_dim1 holo_nums1 entry_holo1_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 11
    15 34 228 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2021 ordered_query1039 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 15 11 34 224 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2025 ordered_query0771 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 11 15 30 224 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2289 ordered_query1035 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 15 11 30 228 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2293 ordered_query0767
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1579_0956 :
    rowColumnCheck integerGrams directData pair1579 956 = true :=
  row_decoded_column integerGrams directData pair1579 pair0956 956 pair_query0956.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair0956 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1579 pair0956 30 34 16 20 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1579.permutations
    pair_query0956.permutations (row_hnum_of_cached_queries integerGrams directData pair1579 pair0956 1579 956 4 1 6 4 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1579
    pair_query0956 holo_map004 holo_dim1 holo_nums1 entry_holo1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 20 34 34 1 30 24 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2026 ordered_query1374 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1224 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 20 16 34 38 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2030 ordered_query1106 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 16 20 30 38 2 25 21 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2294 ordered_query1370 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 20 16 30 34 1 34 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2298 ordered_query1102
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1380 (by decide +kernel) )) scalar057_01)

theorem coefficient_1579_1198 :
    rowColumnCheck integerGrams directData pair1579 1198 = true :=
  row_decoded_column integerGrams directData pair1579 pair1198 1198 pair_query1198.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1198 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579 pair1198 30 34 21 22 0 0 0 0 0 pair_query1579.permutations pair_query1198.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1579 pair1198 1579 1198 4 1 6 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1579 pair_query1198 holo_map004 holo_dim1 holo_nums1 entry_holo1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 21
    22 34 102 2 24 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2031 ordered_query1508 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 22 21 34 98 2 24 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2032 ordered_query1441 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 21 22 30 98 2 27 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2299 ordered_query1504 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 22 21 30 102 2 26 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2300 ordered_query1437
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_1579_1292 :
    rowColumnCheck integerGrams directData pair1579 1292 = true :=
  row_decoded_column integerGrams directData pair1579 pair1292 1292 pair_query1292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1292 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1579 pair1292 30 34 23 27 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1579.permutations
    pair_query1292.permutations (row_hnum_of_cached_queries integerGrams directData pair1579 pair1292 1579 1292 4 1 6 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1579
    pair_query1292 holo_map004 holo_dim1 holo_nums1 entry_holo1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 27 34 2 1 30 24 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query1843 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1224 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 27 23 34 6 2 24 20 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2037 ordered_query1575 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 23 27 30 6 2 25 21 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query2301 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    27 23 30 2 1 34 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2305 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1380 (by decide +kernel) )) scalar057_01)

theorem coefficient_1579_1499 :
    rowColumnCheck integerGrams directData pair1579 1499 = true :=
  row_decoded_column integerGrams directData pair1579 pair1499 1499 pair_query1499.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1499 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579 pair1499 30 34 28 29 0 0 0 0 0 pair_query1579.permutations pair_query1499.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1579 pair1499 1579 1499 4 1 6 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1579 pair_query1499 holo_map004 holo_dim1 holo_nums1 entry_holo1_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 28
    29 34 70 2 24 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2038 ordered_query1977 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 29 28 34 66 2 24 22 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2039 ordered_query1910 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 28 29 30 66 2 27 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2306 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 29 28 30 70 2 26 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2307 ordered_query1906
    mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_1579_1579 :
    rowColumnCheck integerGrams directData pair1579 1579 = true :=
  row_decoded_column integerGrams directData pair1579 pair1579 1579 pair_query1579.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1579 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1579 pair1579 30 34 30 34 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query1579.permutations
    pair_query1579.permutations (row_hnum_of_cached_queries integerGrams directData pair1579 pair1579 1579 1579 4 1 6 6 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query1579
    pair_query1579 holo_map004 holo_dim1 holo_nums1 entry_holo1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 34 34 0 0 30 34 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2044 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 34 30 34 4 1 6 6 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query2044 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 34 30 4 1 16 16 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query2308 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34
    34 30 30 0 0 34 30 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2312 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2308 (by decide +kernel) )) scalar057_06)

theorem coefficient_1579_1751 :
    rowColumnCheck integerGrams directData pair1579 1751 = true :=
  row_decoded_column integerGrams directData pair1579 pair1751 1751 pair_query1751.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1751 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579 pair1751 30 34 35 36 0 0 0 0 0 pair_query1579.permutations pair_query1751.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1579 pair1751 1579 1751 4 1 6 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1579 pair_query1751 holo_map004 holo_dim1 holo_nums1 entry_holo1_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35
    36 34 68 1 6 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2045 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0276 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 36 35 34 64 1 6 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2046 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 35 36 30 64 1 36 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2313 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 36 35 30 68 1 26 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2314 ordered_query2375
    mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1056 (by decide +kernel) )) scalar065_10)

theorem coefficient_1579_1817 :
    rowColumnCheck integerGrams directData pair1579 1817 = true :=
  row_decoded_column integerGrams directData pair1579 pair1817 1817 pair_query1817.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1817 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579
    pair1817 30 34 37 41 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1579.permutations pair_query1817.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1579 pair1817 1579 1817 4 1 6 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1579 pair_query1817 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 37 41 34 33 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2047 ordered_query2781 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 41
    37 34 37 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2051 ordered_query2513 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 37 41 30 37 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2315 ordered_query2777 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 41
    37 30 33 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2319 ordered_query2509 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_1579_1954 :
    rowColumnCheck integerGrams directData pair1579 1954 = true :=
  row_decoded_column integerGrams directData pair1579 pair1954 1954 pair_query1954.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair1954 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579 pair1954 30 34 42 43 0 0 0 0 0 pair_query1579.permutations pair_query1954.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1579 pair1954 1579 1954 4 1 6 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1579 pair_query1954 holo_map004 holo_dim1 holo_nums1 entry_holo1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 42
    43 34 101 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2052 ordered_query2915 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 43 42 34 97 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2053 ordered_query2848 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 42 43 30 97 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2320 ordered_query2911
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 43 42 30 101 3 3 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2321 ordered_query2844 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_1579_2072 :
    rowColumnCheck integerGrams directData pair1579 2072 = true :=
  row_decoded_column integerGrams directData pair1579 pair2072 2072 pair_query2072.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair2072 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579
    pair2072 30 34 47 51 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1579.permutations pair_query2072.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1579 pair2072 1579 2072 4 1 6 8 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1579 pair_query2072 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 47 51 34 49 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2057 ordered_query3451 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 51
    47 34 53 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2061 ordered_query3183 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 47 51 30 53 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2325 ordered_query3447 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 51
    47 30 49 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2329 ordered_query3179 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_1579_2159 :
    rowColumnCheck integerGrams directData pair1579 2159 = true :=
  row_decoded_column integerGrams directData pair1579 pair2159 2159 pair_query2159.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair2159 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579 pair2159 30 34 52 53 0 0 0 0 0 pair_query1579.permutations pair_query2159.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1579 pair2159 1579 2159 4 1 6 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1579 pair_query2159 holo_map004 holo_dim1 holo_nums1 entry_holo1_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 52
    53 34 117 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2062 ordered_query3585 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 53 52 34 113 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2063 ordered_query3518 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 52 53 30 113 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2330 ordered_query3581
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 53 52 30 117 3 3 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2331 ordered_query3514 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_1579_2227 :
    rowColumnCheck integerGrams directData pair1579 2227 = true :=
  row_decoded_column integerGrams directData pair1579 pair2227 2227 pair_query2227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair2227 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579
    pair2227 30 34 57 61 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1579.permutations pair_query2227.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1579 pair2227 1579 2227 4 1 6 9 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1579 pair_query2227 holo_map004
    holo_dim1 holo_nums1 entry_holo1_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 57 61 34 48 2 1 14 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2067 ordered_query4121 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 61
    57 34 52 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2071 ordered_query3853 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 57 61 30 52 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2335 ordered_query4117 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 61
    57 30 48 2 5 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2339 ordered_query3849 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0150 (by decide +kernel) )) scalar057_04)

theorem coefficient_1579_2264 :
    rowColumnCheck integerGrams directData pair1579 2264 = true :=
  row_decoded_column integerGrams directData pair1579 pair2264 2264 pair_query2264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1579 pair2264 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1579 pair2264 30 34 62 63 0 0 0 0 0 pair_query1579.permutations pair_query2264.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1579 pair2264 1579 2264 4 1 6 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1579 pair_query2264 holo_map004 holo_dim1 holo_nums1 entry_holo1_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 62
    63 34 116 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2072 ordered_query4255 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 63 62 34 112 3 1 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2073 ordered_query4188 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 62 63 30 112 3 4 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2340 ordered_query4251
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 63 62 30 116 3 3 8 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2341 ordered_query4184 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

theorem coefficient_1580_0008 :
    rowColumnCheck integerGrams directData pair1580 8 = true :=
  row_decoded_column integerGrams directData pair1580 pair0008 8 pair_query0008.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair0008 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1580 pair0008 30 35 0 8 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query1580.permutations
    pair_query0008.permutations (row_hnum_of_cached_queries integerGrams directData pair1580 pair0008 1580 8 68 1 6 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query1580
    pair_query0008 holo_map068 holo_dim1 holo_nums1 entry_holo1_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 0 8 35 32 1 10 5 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query2010 ordered_query0571 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0405 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 8 0 35 100 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2018 ordered_query0035 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 0 8 30 100 2 17 1 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2345 ordered_query0566 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 8 0 30 32 1 15 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2353 ordered_query0030
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0600 (by decide +kernel) )) scalar057_05)

theorem coefficient_1580_0075 :
    rowColumnCheck integerGrams directData pair1580 75 = true :=
  row_decoded_column integerGrams directData pair1580 pair0075 75 pair_query0075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair0075 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1580
    pair0075 30 35 1 9 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1580.permutations pair_query0075.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1580 pair0075 1580 75 68 1 6 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1580 pair_query0075 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 1 9 35 40 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2011 ordered_query0638 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 9 1
    35 108 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2019 ordered_query0102 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 1 9 30 108 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2346 ordered_query0633 mixed_map108
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 9 1 30 40 2 12 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2354 ordered_query0097 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0337 (by decide +kernel) ))
    scalar057_04)

theorem coefficient_1580_0141 :
    rowColumnCheck integerGrams directData pair1580 141 = true :=
  row_decoded_column integerGrams directData pair1580 pair0141 141 pair_query0141.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair0141 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1580
    pair0141 30 35 2 10 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1580.permutations pair_query0141.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1580 pair0141 1580 141 68 1 6 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1580 pair_query0141 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 10 35 168 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2012 ordered_query0705 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 10
    2 35 236 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2020 ordered_query0169 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 2 10 30 236 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2347
    ordered_query0700 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 10 2 30 168 2 12 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2355 ordered_query0164 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_1580_0206 :
    rowColumnCheck integerGrams directData pair1580 206 = true :=
  row_decoded_column integerGrams directData pair1580 pair0206 206 pair_query0206.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair0206 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1580
    pair0206 30 35 3 11 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1580.permutations pair_query0206.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1580 pair0206 1580 206 68 1 6 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1580 pair_query0206 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 11 35 160 2 10 3 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2013 ordered_query0772 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 11
    3 35 228 3 7 0 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2021 ordered_query0236 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 3 11 30 228 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2348
    ordered_query0767 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 11 3 30 160 2 12 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2356 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0337 (by decide +kernel) )) scalar057_04)

theorem coefficient_1580_0270 :
    rowColumnCheck integerGrams directData pair1580 270 = true :=
  row_decoded_column integerGrams directData pair1580 pair0270 270 pair_query0270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair0270 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1580 pair0270 30 35 4 12 0 0 0 0 0 pair_query1580.permutations pair_query0270.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1580 pair0270 1580 270 68 1 6 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1580 pair_query0270 holo_map068 holo_dim1 holo_nums1 entry_holo1_0130 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    4 12 35 36 2 10 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2014 ordered_query0839 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 12 4 35 96 2 10 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2022 ordered_query0303 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 12 30 96 2 18 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2349 ordered_query0834
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 12 4 30 36 2 18 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2357 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) )) scalar065_10)

theorem coefficient_1580_0333 :
    rowColumnCheck integerGrams directData pair1580 333 = true :=
  row_decoded_column integerGrams directData pair1580 pair0333 333 pair_query0333.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair0333 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1580 pair0333 30 35 5 13 0 0 0 0 0 pair_query1580.permutations pair_query0333.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1580 pair0333 1580 333 68 1 6 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1580 pair_query0333 holo_map068 holo_dim1 holo_nums1 entry_holo1_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    5 13 35 44 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2015 ordered_query0906 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 13 5 35 104 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2023 ordered_query0370 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 5 13 30 104 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2350 ordered_query0901 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 13 5 30 44 3 12 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2358 ordered_query0365 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1580_0395 :
    rowColumnCheck integerGrams directData pair1580 395 = true :=
  row_decoded_column integerGrams directData pair1580 pair0395 395 pair_query0395.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair0395 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1580 pair0395 30 35 6 14 0 0 0 0 0 pair_query1580.permutations pair_query0395.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1580 pair0395 1580 395 68 1 6 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1580 pair_query0395 holo_map068 holo_dim1 holo_nums1 entry_holo1_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    6 14 35 172 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2016 ordered_query0973 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 14 6 35 232 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2024 ordered_query0437 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 6 14 30 232 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2351 ordered_query0968 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 14 6 30 172 3 12 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2359 ordered_query0432 mixed_map172
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1580_0456 :
    rowColumnCheck integerGrams directData pair1580 456 = true :=
  row_decoded_column integerGrams directData pair1580 pair0456 456 pair_query0456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair0456 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1580 pair0456 30 35 7 15 0 0 0 0 0 pair_query1580.permutations pair_query0456.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1580 pair0456 1580 456 68 1 6 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1580 pair_query0456 holo_map068 holo_dim1 holo_nums1 entry_holo1_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    7 15 35 164 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2017 ordered_query1040 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 15 7 35 224 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2025 ordered_query0504 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 7 15 30 224 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2352 ordered_query1035 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 15 7 30 164 3 12 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2360 ordered_query0499 mixed_map164
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1580_0957 :
    rowColumnCheck integerGrams directData pair1580 957 = true :=
  row_decoded_column integerGrams directData pair1580 pair0957 957 pair_query0957.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair0957 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1580 pair0957 30 35 16 21 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1580.permutations
    pair_query0957.permutations (row_hnum_of_cached_queries integerGrams directData pair1580 pair0957 1580 957 68 1 6 4 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1580
    pair_query0957 holo_map068 holo_dim1 holo_nums1 entry_holo1_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 16 21 35 34 1 30 25 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2026 ordered_query1442 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1225 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 21 16 35 102 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2031 ordered_query1107 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 16 21 30 102 2 25 21 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2361 ordered_query1437 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 21 16 30 34 1 35 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2366 ordered_query1102
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1420 (by decide +kernel) )) scalar057_01)

theorem coefficient_1580_1152 :
    rowColumnCheck integerGrams directData pair1580 1152 = true :=
  row_decoded_column integerGrams directData pair1580 pair1152 1152 pair_query1152.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair1152 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1580 pair1152 30 35 20 22 0 0 0 0 0 pair_query1580.permutations pair_query1152.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1580 pair1152 1580 1152 68 1 6 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1580 pair_query1152 holo_map068 holo_dim1 holo_nums1 entry_holo1_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 20 22 35 38 2 24 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2030 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 22 20 35 98 2 24 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2032 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 22 30 98 2 26 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2365 ordered_query1504 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 20 30 38 2 26 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2367 ordered_query1370
    mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_1580_1293 :
    rowColumnCheck integerGrams directData pair1580 1293 = true :=
  row_decoded_column integerGrams directData pair1580 pair1293 1293 pair_query1293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair1293 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1580 pair1293 30 35 23 28 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1580.permutations
    pair_query1293.permutations (row_hnum_of_cached_queries integerGrams directData pair1580 pair1293 1580 1293 68 1 6 5 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1580
    pair_query1293 holo_map068 holo_dim1 holo_nums1 entry_holo1_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 23 28 35 2 1 30 25 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130)
    IntegerQuarticData.mixed1 ordered_query2033 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1225 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 28 23 35 70 2 24 20 28 1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2038 ordered_query1576 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 23 28 30 70 2 25 21 28 1 1 (-42773871995809451815868459910) (-42773871995809451815868459910)
    IntegerQuarticData.mixed2 ordered_query2368 ordered_query1906 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    28 23 30 2 1 35 20 40 1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2373 ordered_query1571 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1420 (by decide +kernel) )) scalar057_01)

theorem coefficient_1580_1460 :
    rowColumnCheck integerGrams directData pair1580 1460 = true :=
  row_decoded_column integerGrams directData pair1580 pair1460 1460 pair_query1460.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair1460 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1580 pair1460 30 35 27 29 0 0 0 0 0 pair_query1580.permutations pair_query1460.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1580 pair1460 1580 1460 68 1 6 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1580 pair_query1460 holo_map068 holo_dim1 holo_nums1 entry_holo1_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 27 29 35 6 2 24 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2037 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 29 27 35 66 2 24 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2039 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 27 29 30 66 2 26 21 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2372 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 27 30 6 2 26 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2374 ordered_query1839 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_1580_1580 :
    rowColumnCheck integerGrams directData pair1580 1580 = true :=
  row_decoded_column integerGrams directData pair1580 pair1580 1580 pair_query1580.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair1580 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1580 pair1580 30 35 30 35 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query1580.permutations
    pair_query1580.permutations (row_hnum_of_cached_queries integerGrams directData pair1580 pair1580 1580 1580 68 1 6 6 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query1580
    pair_query1580 holo_map068 holo_dim1 holo_nums1 entry_holo1_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 30 35 35 0 0 30 35 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query2040 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2045 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 30 35 30 35 68 1 6 6 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query2045 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 35 30 68 1 16 16 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query2375 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    35 30 30 0 0 35 30 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2380 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2375 (by decide +kernel) )) scalar057_06)

theorem coefficient_1580_1719 :
    rowColumnCheck integerGrams directData pair1580 1719 = true :=
  row_decoded_column integerGrams directData pair1580 pair1719 1719 pair_query1719.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair1719 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1580 pair1719 30 35 34 36 0 0 0 0 0 pair_query1580.permutations pair_query1719.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1580 pair1719 1580 1719 68 1 6 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1580 pair_query1719 holo_map068 holo_dim1 holo_nums1 entry_holo1_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 34 36 35 4 1 6 36 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2044 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0276 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 36 34 35 64 1 6 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2046 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 36 30 64 1 26 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2379 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 34 30 4 1 26 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381 ordered_query2308 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1056 (by decide +kernel) )) scalar065_10)

theorem coefficient_1580_1818 :
    rowColumnCheck integerGrams directData pair1580 1818 = true :=
  row_decoded_column integerGrams directData pair1580 pair1818 1818 pair_query1818.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair1818 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1580
    pair1818 30 35 37 42 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1580.permutations pair_query1818.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1580 pair1818 1580 1818 68 1 6 7 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1580 pair_query1818 holo_map068
    holo_dim1 holo_nums1 entry_holo1_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 37 42 35 33 2 1 15 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2047 ordered_query2849 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 42
    37 35 101 3 1 7 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2052 ordered_query2514 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 37 42 30 101 3 2 8 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2382 ordered_query2844 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 42
    37 30 33 2 6 10 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2387 ordered_query2509 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0178 (by decide +kernel) )) scalar057_04)

theorem coefficient_1580_1929 :
    rowColumnCheck integerGrams directData pair1580 1929 = true :=
  row_decoded_column integerGrams directData pair1580 pair1929 1929 pair_query1929.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1580 pair1929 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1580 pair1929 30 35 41 43 0 0 0 0 0 pair_query1580.permutations pair_query1929.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1580 pair1929 1580 1929 68 1 6 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1580 pair_query1929 holo_map068 holo_dim1 holo_nums1 entry_holo1_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    30 41 43 35 37 3 1 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2051 ordered_query2916 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 30 43 41 35 97 3 1 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2053 ordered_query2782 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 41 43 30 97 3 3 8 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2386 ordered_query2911
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 43 41 30 37 3 3 8 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2388 ordered_query2777 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0062 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
