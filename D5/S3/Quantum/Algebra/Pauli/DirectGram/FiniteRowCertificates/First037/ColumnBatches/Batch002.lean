/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First037/ColumnBatches/Batch002.coefficient_1818_2228
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Entries037Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1818_2228 :
    rowColumnCheck integerGrams directData pair1818 2228 = true :=
  row_decoded_column integerGrams directData pair1818 pair2228 2228 pair_query2228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair2228 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1818 pair2228 37 42 57 62 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1818.permutations
    pair_query2228.permutations (row_hnum_of_cached_queries integerGrams directData pair1818 pair2228 1818 2228 68 1 7 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1818
    pair_query2228 holo_map068 holo_dim1 holo_nums1 entry_holo1_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 57 62 42 17 1 20 35 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2536 ordered_query4196 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0835 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 62 57 42 85 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2541 ordered_query3861 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 57 62 37 85 2 21 25 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2871 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 42 62 57 37 17 1 25 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2876 ordered_query3856
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1030 (by decide +kernel) )) scalar057_01)

theorem coefficient_1818_2259 :
    rowColumnCheck integerGrams directData pair1818 2259 = true :=
  row_decoded_column integerGrams directData pair1818 pair2259 2259 pair_query2259.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1818 pair2259 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1818 pair2259 37 42 61 63 0 0 0 0 0 pair_query1818.permutations pair_query2259.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1818 pair2259 1818 2259 68 1 7 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1818 pair_query2259 holo_map068 holo_dim1 holo_nums1 entry_holo1_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 61 63 42 21 2 20 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2540 ordered_query4263 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 63 61 42 81 2 20 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2542 ordered_query4129 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0587 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 61 63 37 81 2 22 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2875 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 63 61 37 21 2 22 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2877 ordered_query4124
    mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) )) scalar065_10)

theorem coefficient_1819_0012 :
    rowColumnCheck integerGrams directData pair1819 12 = true :=
  row_decoded_column integerGrams directData pair1819 pair0012 12 pair_query0012.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair0012 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1819 pair0012 37 43 0 12 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query1819.permutations
    pair_query0012.permutations (row_hnum_of_cached_queries integerGrams directData pair1819 pair0012 1819 12 64 1 7 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query1819
    pair_query0012 holo_map064 holo_dim1 holo_nums1 entry_holo1_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 0 12 43 1 1 10 6 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query2479 ordered_query0847 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0406 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 12 0 43 65 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2491 ordered_query0043 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 0 12 37 65 2 17 1 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540)
    IntegerQuarticData.mixed2 ordered_query2881 ordered_query0841 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    12 0 37 1 1 16 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2893 ordered_query0037 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0640 (by decide +kernel) )) scalar057_05)

theorem coefficient_1819_0079 :
    rowColumnCheck integerGrams directData pair1819 79 = true :=
  row_decoded_column integerGrams directData pair1819 pair0079 79 pair_query0079.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair0079 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819
    pair0079 37 43 1 13 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1819.permutations pair_query0079.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1819 pair0079 1819 79 64 1 7 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1819 pair_query0079 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 1 13 43 9 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2480 ordered_query0914 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 13 1 43 73 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2492 ordered_query0110 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 1 13 37 73 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2882 ordered_query0908 mixed_map073
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 13 1 37 9 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2894 ordered_query0104 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_1819_0145 :
    rowColumnCheck integerGrams directData pair1819 145 = true :=
  row_decoded_column integerGrams directData pair1819 pair0145 145 pair_query0145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair0145 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819
    pair0145 37 43 2 14 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1819.permutations pair_query0145.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1819 pair0145 1819 145 64 1 7 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1819 pair_query0145 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 2 14 43 137 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2481 ordered_query0981 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 14 2 43 201 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2493 ordered_query0177 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 2 14 37 201 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2883 ordered_query0975 mixed_map201
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 14 2 37 137 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2895 ordered_query0171 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_1819_0210 :
    rowColumnCheck integerGrams directData pair1819 210 = true :=
  row_decoded_column integerGrams directData pair1819 pair0210 210 pair_query0210.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair0210 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819
    pair0210 37 43 3 15 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1819.permutations pair_query0210.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1819 pair0210 1819 210 64 1 7 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1819 pair_query0210 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 3 15 43 129 2 10 4 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2482 ordered_query1048 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 15 3 43 193 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2494 ordered_query0244 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 3 15 37 193 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2884 ordered_query1042 mixed_map193
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 15 3 37 129 2 13 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2896 ordered_query0238 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0365 (by decide +kernel) )) scalar057_04)

theorem coefficient_1819_0266 :
    rowColumnCheck integerGrams directData pair1819 266 = true :=
  row_decoded_column integerGrams directData pair1819 pair0266 266 pair_query0266.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair0266 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819 pair0266 37 43 4 8 0 0 0 0 0 pair_query1819.permutations pair_query0266.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1819 pair0266 1819 266 64 1 7 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1819 pair_query0266 holo_map064 holo_dim1 holo_nums1 entry_holo1_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    4 8 43 5 2 10 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2483 ordered_query0579 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 8 4 43 69 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2487 ordered_query0311 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 4 8 37 69 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2885 ordered_query0573 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 8 4 37 5 2 19 1 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2889 ordered_query0305 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) )) scalar065_10)

theorem coefficient_1819_0329 :
    rowColumnCheck integerGrams directData pair1819 329 = true :=
  row_decoded_column integerGrams directData pair1819 pair0329 329 pair_query0329.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair0329 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819 pair0329 37 43 5 9 0 0 0 0 0 pair_query1819.permutations pair_query0329.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1819 pair0329 1819 329 64 1 7 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1819 pair_query0329 holo_map064 holo_dim1 holo_nums1 entry_holo1_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    5 9 43 13 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2484 ordered_query0646 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 9 5 43 77 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2488 ordered_query0378 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 5 9 37 77 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2886 ordered_query0640 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 9 5 37 13 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2890 ordered_query0372 mixed_map013 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_1819_0391 :
    rowColumnCheck integerGrams directData pair1819 391 = true :=
  row_decoded_column integerGrams directData pair1819 pair0391 391 pair_query0391.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair0391 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819 pair0391 37 43 6 10 0 0 0 0 0 pair_query1819.permutations pair_query0391.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1819 pair0391 1819 391 64 1 7 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1819 pair_query0391 holo_map064 holo_dim1 holo_nums1 entry_holo1_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    6 10 43 141 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2485 ordered_query0713 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 10 6 43 205 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2489 ordered_query0445 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 6 10 37 205 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2887 ordered_query0707 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 10 6 37 141 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2891 ordered_query0439 mixed_map141
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_1819_0452 :
    rowColumnCheck integerGrams directData pair1819 452 = true :=
  row_decoded_column integerGrams directData pair1819 pair0452 452 pair_query0452.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair0452 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819 pair0452 37 43 7 11 0 0 0 0 0 pair_query1819.permutations pair_query0452.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1819 pair0452 1819 452 64 1 7 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1819 pair_query0452 holo_map064 holo_dim1 holo_nums1 entry_holo1_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    7 11 43 133 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2486 ordered_query0780 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 11 7 43 197 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2490 ordered_query0512 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 7 11 37 197 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2888 ordered_query0774 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 11 7 37 133 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2892 ordered_query0506 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_1819_0958 :
    rowColumnCheck integerGrams directData pair1819 958 = true :=
  row_decoded_column integerGrams directData pair1819 pair0958 958 pair_query0958.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair0958 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819
    pair0958 37 43 16 22 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1819.permutations pair_query0958.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1819 pair0958 1819 958 64 1 7 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1819 pair_query0958 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 16 22 43 3 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2495 ordered_query1517 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 22
    16 43 67 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2501 ordered_query1115 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 16 22 37 67 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2897
    ordered_query1511 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 22 16 37 3 2 16 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2903 ordered_query1109 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_1819_1151 :
    rowColumnCheck integerGrams directData pair1819 1151 = true :=
  row_decoded_column integerGrams directData pair1819 pair1151 1151 pair_query1151.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair1151 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819 pair1151 37 43 20 21 0 0 0 0 0 pair_query1819.permutations pair_query1151.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1819 pair1151 1819 1151 64 1 7 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1819 pair_query1151 holo_map064 holo_dim1 holo_nums1 entry_holo1_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 20 21 43 7 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2499 ordered_query1450 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 21 20 43 71 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2500 ordered_query1383 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 20 21 37 71 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2901 ordered_query1444 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 21 20 37 7 3 10 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2902 ordered_query1377 mixed_map007
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_1819_1294 :
    rowColumnCheck integerGrams directData pair1819 1294 = true :=
  row_decoded_column integerGrams directData pair1819 pair1294 1294 pair_query1294.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair1294 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819
    pair1294 37 43 23 29 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1819.permutations pair_query1294.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1819 pair1294 1819 1294 64 1 7 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1819 pair_query1294 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 23 29 43 35 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2502 ordered_query1986 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 29
    23 43 99 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2508 ordered_query1584 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 23 29 37 99 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2904
    ordered_query1980 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 29 23 37 35 2 16 1 28 1 1
    3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2910 ordered_query1578 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_1819_1459 :
    rowColumnCheck integerGrams directData pair1819 1459 = true :=
  row_decoded_column integerGrams directData pair1819 pair1459 1459 pair_query1459.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair1459 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819 pair1459 37 43 27 28 0 0 0 0 0 pair_query1819.permutations pair_query1459.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1819 pair1459 1819 1459 64 1 7 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1819 pair_query1459 holo_map064 holo_dim1 holo_nums1 entry_holo1_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 27 28 43 39 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2506 ordered_query1919 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 28 27 43 103 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2507 ordered_query1852 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 27 28 37 103 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2908 ordered_query1913 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 28 27 37 39 3 10 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2909 ordered_query1846 mixed_map039
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_1819_1581 :
    rowColumnCheck integerGrams directData pair1819 1581 = true :=
  row_decoded_column integerGrams directData pair1819 pair1581 1581 pair_query1581.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair1581 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819
    pair1581 37 43 30 36 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1819.permutations pair_query1581.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1819 pair1581 1819 1581 64 1 7 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1819 pair_query1581 holo_map064
    holo_dim1 holo_nums1 entry_holo1_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 30 36 43 33 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2509 ordered_query2455 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 36
    30 43 97 3 7 1 18 1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2515 ordered_query2053 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 30 36 37 97 3 8 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
    ordered_query2911 ordered_query2449 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 36
    30 37 33 2 16 1 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2917 ordered_query2047 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0449 (by decide +kernel) )) scalar057_04)

theorem coefficient_1819_1718 :
    rowColumnCheck integerGrams directData pair1819 1718 = true :=
  row_decoded_column integerGrams directData pair1819 pair1718 1718 pair_query1718.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair1718 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819 pair1718 37 43 34 35 0 0 0 0 0 pair_query1819.permutations pair_query1718.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1819 pair1718 1819 1718 64 1 7 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1819 pair_query1718 holo_map064 holo_dim1 holo_nums1 entry_holo1_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 34 35 43 37 3 7 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2513 ordered_query2388 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 35 34 43 101 3 7 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2514 ordered_query2321 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0129 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 34 35 37 101 3 10 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2915 ordered_query2382
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 35 34 37 37 3 10 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2916 ordered_query2315 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0182 (by decide +kernel) )) scalar065_10)

theorem coefficient_1819_1819 :
    rowColumnCheck integerGrams directData pair1819 1819 = true :=
  row_decoded_column integerGrams directData pair1819 pair1819 1819 pair_query1819.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair1819 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1819 pair1819 37 43 37 43 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query1819.permutations
    pair_query1819.permutations (row_hnum_of_cached_queries integerGrams directData pair1819 pair1819 1819 1819 64 1 7 7 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query1819
    pair_query1819 holo_map064 holo_dim1 holo_nums1 entry_holo1_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 43 43 0 0 37 43 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query2516 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2522 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 43 37 43 64 1 7 7 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query2522 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 43 37 64 1 17 17 40 1 1 61196694236783576917137692000 61196694236783576917137692000
    IntegerQuarticData.mixed1 ordered_query2918 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0697 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    43 37 37 0 0 43 37 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2924 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2918 (by decide +kernel) )) scalar057_06)

theorem coefficient_1819_1928 :
    rowColumnCheck integerGrams directData pair1819 1928 = true :=
  row_decoded_column integerGrams directData pair1819 pair1928 1928 pair_query1928.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair1928 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819 pair1928 37 43 41 42 0 0 0 0 0 pair_query1819.permutations pair_query1928.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1819 pair1928 1819 1928 64 1 7 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1819 pair_query1928 holo_map064 holo_dim1 holo_nums1 entry_holo1_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 41 42 43 4 1 7 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2520 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0307 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 42 41 43 68 1 7 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2521 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 41 42 37 68 1 37 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2922 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 41 37 4 1 37 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2923 ordered_query2784 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1497 (by decide +kernel) )) scalar065_10)

theorem coefficient_1819_2074 :
    rowColumnCheck integerGrams directData pair1819 2074 = true :=
  row_decoded_column integerGrams directData pair1819 pair2074 2074 pair_query2074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair2074 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1819 pair2074 37 43 47 53 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1819.permutations
    pair_query2074.permutations (row_hnum_of_cached_queries integerGrams directData pair1819 pair2074 1819 2074 64 1 7 8 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1819
    pair_query2074 holo_map064 holo_dim1 holo_nums1 entry_holo1_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 47 53 43 16 1 30 26 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2526 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1226 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 53 47 43 80 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2532 ordered_query3192
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 47 53 37 80 2 25 21 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2928 ordered_query3588 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 53 47 37 16 1 36 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query2934 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1460 (by decide +kernel) )) scalar057_01)

theorem coefficient_1819_2143 :
    rowColumnCheck integerGrams directData pair1819 2143 = true :=
  row_decoded_column integerGrams directData pair1819 pair2143 2143 pair_query2143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair2143 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819 pair2143 37 43 51 52 0 0 0 0 0 pair_query1819.permutations pair_query2143.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1819 pair2143 1819 2143 64 1 7 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1819 pair_query2143 holo_map064 holo_dim1 holo_nums1 entry_holo1_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 51 52 43 20 2 24 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2530 ordered_query3527 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 52 51 43 84 2 24 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2531 ordered_query3460 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 51 52 37 84 2 27 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query2932 ordered_query3521 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 52
    51 37 20 2 27 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2933 ordered_query3454 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_1819_2229 :
    rowColumnCheck integerGrams directData pair1819 2229 = true :=
  row_decoded_column integerGrams directData pair1819 pair2229 2229 pair_query2229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair2229 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1819 pair2229 37 43 57 63 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1819.permutations
    pair_query2229.permutations (row_hnum_of_cached_queries integerGrams directData pair1819 pair2229 1819 2229 64 1 7 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1819
    pair_query2229 holo_map064 holo_dim1 holo_nums1 entry_holo1_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 57 63 43 17 1 20 36 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2536 ordered_query4264 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0836 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 63 57 43 81 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2542 ordered_query3862 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 57 63 37 81 2 21 25 28 (-1) (-1) (-42773871995809451815868459910)
    (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2938 ordered_query4258 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0613 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 63 57 37 17 1 26 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2944 ordered_query3856
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1070 (by decide +kernel) )) scalar057_01)

theorem coefficient_1819_2258 :
    rowColumnCheck integerGrams directData pair1819 2258 = true :=
  row_decoded_column integerGrams directData pair1819 pair2258 2258 pair_query2258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1819 pair2258 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1819 pair2258 37 43 61 62 0 0 0 0 0 pair_query1819.permutations pair_query2258.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1819 pair2258 1819 2258 64 1 7 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1819 pair_query2258 holo_map064 holo_dim1 holo_nums1 entry_holo1_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 61 62 43 21 2 20 26 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2540 ordered_query4197 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 62 61 43 85 2 20 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2541 ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 61 62 37 85 2 23 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2942 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 62 61 37 21 2 23 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2943 ordered_query4124
    mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) )) scalar065_10)

theorem coefficient_1820_0016 :
    rowColumnCheck integerGrams directData pair1820 16 = true :=
  row_decoded_column integerGrams directData pair1820 pair0016 16 pair_query0016.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0016 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1820 pair0016 37 44 0 16 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query1820.permutations
    pair_query0016.permutations (row_hnum_of_cached_queries integerGrams directData pair1820 pair0016 1820 16 2 1 7 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query1820
    pair_query0016 holo_map002 holo_dim1 holo_nums1 entry_holo1_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 0 16 44 1 1 10 7 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query2479 ordered_query1116 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0407 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 16 0 44 3 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2495 ordered_query0044 First066Data.first066_mixed_map003
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 0 16 37 3 2 17 1 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2948 ordered_query1109 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 16 0 37 1 1 17 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query2964 ordered_query0037
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0680 (by decide +kernel) )) scalar057_05)

theorem coefficient_1820_0083 :
    rowColumnCheck integerGrams directData pair1820 83 = true :=
  row_decoded_column integerGrams directData pair1820 pair0083 83 pair_query0083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0083 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820
    pair0083 37 44 1 17 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1820.permutations pair_query0083.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1820 pair0083 1820 83 2 1 7 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0083 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 1 17 44 9 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2480 ordered_query1183 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 17 1 44 11 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2496 ordered_query0111 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 44 1 17 37 11 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2949 ordered_query1176 mixed_map011
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 17 1 37 9 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2965 ordered_query0104 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_1820_0149 :
    rowColumnCheck integerGrams directData pair1820 149 = true :=
  row_decoded_column integerGrams directData pair1820 pair0149 149 pair_query0149.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0149 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820
    pair0149 37 44 2 18 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1820.permutations pair_query0149.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1820 pair0149 1820 149 2 1 7 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0149 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 2 18 44 137 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2481 ordered_query1250 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 18 2 44 139 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2497 ordered_query0178 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 44 2 18 37 139 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2950 ordered_query1243 mixed_map139
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 18 2 37 137 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2966 ordered_query0171 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_1820_0214 :
    rowColumnCheck integerGrams directData pair1820 214 = true :=
  row_decoded_column integerGrams directData pair1820 pair0214 214 pair_query0214.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0214 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820
    pair0214 37 44 3 19 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1820.permutations pair_query0214.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1820 pair0214 1820 214 2 1 7 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0214 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 3 19 44 129 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2482 ordered_query1317 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 19 3 44 131 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2498 ordered_query0245 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 44 3 19 37 131 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2951 ordered_query1310 mixed_map131
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 19 3 37 129 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2967 ordered_query0238 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_1820_0278 :
    rowColumnCheck integerGrams directData pair1820 278 = true :=
  row_decoded_column integerGrams directData pair1820 pair0278 278 pair_query0278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0278 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820
    pair0278 37 44 4 20 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1820.permutations pair_query0278.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1820 pair0278 1820 278 2 1 7 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0278 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 4 20 44 5 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2483 ordered_query1384 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 20 4 44 7 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2499 ordered_query0312 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 44 4 20 37 7 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2952 ordered_query1377 mixed_map007
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 20 4 37 5 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2968 ordered_query0305 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_1820_0521 :
    rowColumnCheck integerGrams directData pair1820 521 = true :=
  row_decoded_column integerGrams directData pair1820 pair0521 521 pair_query0521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0521 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820
    pair0521 37 44 8 21 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1820.permutations pair_query0521.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1820 pair0521 1820 521 2 1 7 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0521 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 8 21 44 69 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2487 ordered_query1451 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 21 8 44 71 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2500 ordered_query0580 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 44 8 21 37 71 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2956 ordered_query1444 mixed_map071
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 21 8 37 69 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2969 ordered_query0573 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_1820_0748 :
    rowColumnCheck integerGrams directData pair1820 748 = true :=
  row_decoded_column integerGrams directData pair1820 pair0748 748 pair_query0748.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair0748 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820
    pair0748 37 44 12 22 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1820.permutations pair_query0748.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1820 pair0748 1820 748 2 1 7 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1820 pair_query0748 holo_map002
    holo_dim1 holo_nums1 entry_holo1_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 12 22 44 65 2 10 5 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2491 ordered_query1518 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0285 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 22 12 44 67 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2501 ordered_query0848 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 44 12 22 37 67 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query2960 ordered_query1511 mixed_map067
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 22 12 37 65 2 14 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query2970 ordered_query0841 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0393 (by decide +kernel) )) scalar057_04)

theorem coefficient_1820_1295 :
    rowColumnCheck integerGrams directData pair1820 1295 = true :=
  row_decoded_column integerGrams directData pair1820 pair1295 1295 pair_query1295.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1295 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820 pair1295 37 44 23 30 0 0 0 0 0 pair_query1820.permutations pair_query1295.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1820 pair1295 1820 1295 2 1 7 10 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1295 holo_map002 holo_dim1 holo_nums1 entry_holo1_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 23
    30 44 35 2 10 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2502 ordered_query2054 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 30 23 44 33 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2509 ordered_query1585 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 23 30 37 33 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2971 ordered_query2047
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 30 23 37 35 2 18 1 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2978 ordered_query1578 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) )) scalar065_10)

theorem coefficient_1820_1339 :
    rowColumnCheck integerGrams directData pair1820 1339 = true :=
  row_decoded_column integerGrams directData pair1820 pair1339 1339 pair_query1339.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1339 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820 pair1339 37 44 24 31 0 0 0 0 0 pair_query1820.permutations pair_query1339.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1820 pair1339 1820 1339 2 1 7 11 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1339 holo_map002 holo_dim1 holo_nums1 entry_holo1_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 24
    31 44 43 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2503 ordered_query2121 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 31 24 44 41 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2510 ordered_query1652 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 24 31 37 41 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2972 ordered_query2114
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 31 24 37 43 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2979 ordered_query1645 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1820_1382 :
    rowColumnCheck integerGrams directData pair1820 1382 = true :=
  row_decoded_column integerGrams directData pair1820 pair1382 1382 pair_query1382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1382 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820 pair1382 37 44 25 32 0 0 0 0 0 pair_query1820.permutations pair_query1382.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1820 pair1382 1820 1382 2 1 7 12 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1382 holo_map002 holo_dim1 holo_nums1 entry_holo1_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 25
    32 44 171 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2504 ordered_query2188 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 32 25 44 169 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2511 ordered_query1719 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 25 32 37 169 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2973 ordered_query2181
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 32 25 37 171 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2980 ordered_query1712 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1820_1424 :
    rowColumnCheck integerGrams directData pair1820 1424 = true :=
  row_decoded_column integerGrams directData pair1820 pair1424 1424 pair_query1424.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1424 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820 pair1424 37 44 26 33 0 0 0 0 0 pair_query1820.permutations pair_query1424.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1820 pair1424 1820 1424 2 1 7 13 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1424 holo_map002 holo_dim1 holo_nums1 entry_holo1_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 26
    33 44 163 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2505 ordered_query2255 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 33 26 44 161 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2512 ordered_query1786 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 26 33 37 161 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2974 ordered_query2248
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 33 26 37 163 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2981 ordered_query1779 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1820_1465 :
    rowColumnCheck integerGrams directData pair1820 1465 = true :=
  row_decoded_column integerGrams directData pair1820 pair1465 1465 pair_query1465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1465 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820 pair1465 37 44 27 34 0 0 0 0 0 pair_query1820.permutations pair_query1465.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1820 pair1465 1820 1465 2 1 7 14 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1465 holo_map002 holo_dim1 holo_nums1 entry_holo1_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 27
    34 44 39 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2506 ordered_query2322 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 34 27 44 37 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2513 ordered_query1853 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 27 34 37 37 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2975 ordered_query2315
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 34 27 37 39 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2982 ordered_query1846 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1820_1505 :
    rowColumnCheck integerGrams directData pair1820 1505 = true :=
  row_decoded_column integerGrams directData pair1820 pair1505 1505 pair_query1505.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1505 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820 pair1505 37 44 28 35 0 0 0 0 0 pair_query1820.permutations pair_query1505.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1820 pair1505 1820 1505 2 1 7 15 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1505 holo_map002 holo_dim1 holo_nums1 entry_holo1_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 28
    35 44 103 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2507 ordered_query2389 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 35 28 44 101 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2514 ordered_query1920 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 28 35 37 101 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2976 ordered_query2382
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 35 28 37 103 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2983 ordered_query1913 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1820_1544 :
    rowColumnCheck integerGrams directData pair1820 1544 = true :=
  row_decoded_column integerGrams directData pair1820 pair1544 1544 pair_query1544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1544 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820 pair1544 37 44 29 36 0 0 0 0 0 pair_query1820.permutations pair_query1544.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1820 pair1544 1820 1544 2 1 7 16 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1820 pair_query1544 holo_map002 holo_dim1 holo_nums1 entry_holo1_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 29
    36 44 99 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2508 ordered_query2456 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 36 29 44 97 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2515 ordered_query1987 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 29 36 37 97 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2977 ordered_query2449
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 36 29 37 99 3 12 2 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2984 ordered_query1980 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1820_1820 :
    rowColumnCheck integerGrams directData pair1820 1820 = true :=
  row_decoded_column integerGrams directData pair1820 pair1820 1820 pair_query1820.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair1820 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1820 pair1820 37 44 37 44 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query1820.permutations
    pair_query1820.permutations (row_hnum_of_cached_queries integerGrams directData pair1820 pair1820 1820 1820 2 1 7 7 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query1820
    pair_query1820 holo_map002 holo_dim1 holo_nums1 entry_holo1_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 44 44 0 0 37 44 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query2516 ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2523 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 44 37 44 2 1 7 7 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query2523 ordered_query2523 First066Data.first066_mixed_map002
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 37 44 37 2 1 17 17 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query2985 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0697 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 44 37 37 0 0 44 37 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query2992 ordered_query2516
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2985 (by decide +kernel) )) scalar057_06)

theorem coefficient_1820_2026 :
    rowColumnCheck integerGrams directData pair1820 2026 = true :=
  row_decoded_column integerGrams directData pair1820 pair2026 2026 pair_query2026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair2026 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820 pair2026 37 44 45 46 0 0 0 0 0 pair_query1820.permutations pair_query2026.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1820 pair2026 1820 2026 2 1 7 17 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1820 pair_query2026 holo_map002 holo_dim1 holo_nums1 entry_holo1_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 45
    46 44 34 1 7 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2524 ordered_query3126 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0317 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 46 45 44 32 1 7 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2525 ordered_query3059 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 45 46 37 32 1 37 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2993 ordered_query3119
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 46 45 37 34 1 27 17 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query2994 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1820_2075 :
    rowColumnCheck integerGrams directData pair1820 2075 = true :=
  row_decoded_column integerGrams directData pair1820 pair2075 2075 pair_query2075.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair2075 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1820 pair2075 37 44 47 54 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1820.permutations
    pair_query2075.permutations (row_hnum_of_cached_queries integerGrams directData pair1820 pair2075 1820 2075 2 1 7 8 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1820
    pair_query2075 holo_map002 holo_dim1 holo_nums1 entry_holo1_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 47 54 44 16 1 30 27 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2526 ordered_query3662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1227 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 54 47 44 18 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2533 ordered_query3193
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 47 54 37 18 2 25 21 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query2995 ordered_query3655 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 54 47 37 16 1 37 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3002 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1500 (by decide +kernel) )) scalar057_01)

theorem coefficient_1820_2201 :
    rowColumnCheck integerGrams directData pair1820 2201 = true :=
  row_decoded_column integerGrams directData pair1820 pair2201 2201 pair_query2201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair2201 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820 pair2201 37 44 55 56 0 0 0 0 0 pair_query1820.permutations pair_query2201.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1820 pair2201 1820 2201 2 1 7 18 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1820 pair_query2201 holo_map002 holo_dim1 holo_nums1 entry_holo1_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 55
    56 44 50 2 24 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2534 ordered_query3796 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 56 55 44 48 2 24 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2535 ordered_query3729 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0694 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 55 56 37 48 2 27 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3003 ordered_query3789
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0777 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 56 55 37 50 2 26 21 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3004 ordered_query3722 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) )) scalar065_10)

theorem coefficient_1820_2230 :
    rowColumnCheck integerGrams directData pair1820 2230 = true :=
  row_decoded_column integerGrams directData pair1820 pair2230 2230 pair_query2230.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair2230 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1820 pair2230 37 44 57 64 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1820.permutations
    pair_query2230.permutations (row_hnum_of_cached_queries integerGrams directData pair1820 pair2230 1820 2230 2 1 7 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1820
    pair_query2230 holo_map002 holo_dim1 holo_nums1 entry_holo1_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 57 64 44 17 1 20 37 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2536 ordered_query4332 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0837 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 64 57 44 19 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2543 ordered_query3863
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 57 64 37 19 2 21 25 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3005 ordered_query4325 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 64 57 37 17 1 27 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3012 ordered_query3856 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1110 (by decide +kernel) )) scalar057_01)

theorem coefficient_1820_2276 :
    rowColumnCheck integerGrams directData pair1820 2276 = true :=
  row_decoded_column integerGrams directData pair1820 pair2276 2276 pair_query2276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1820 pair2276 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1820 pair2276 37 44 65 66 0 0 0 0 0 pair_query1820.permutations pair_query2276.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1820 pair2276 1820 2276 2 1 7 19 20 1 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1820 pair_query2276 holo_map002 holo_dim1 holo_nums1 entry_holo1_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 65
    66 44 51 2 20 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2544 ordered_query4466 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 66 65 44 49 2 20 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2545 ordered_query4399 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0586 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 65 66 37 49 2 23 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3013 ordered_query4459
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0669 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 66 65 37 51 2 22 25 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3014 ordered_query4392 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) )) scalar065_10)

theorem coefficient_1821_0023 :
    rowColumnCheck integerGrams directData pair1821 23 = true :=
  row_decoded_column integerGrams directData pair1821 pair0023 23 pair_query0023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair0023 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1821 pair0023 37 45 0 23 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query1821.permutations
    pair_query0023.permutations (row_hnum_of_cached_queries integerGrams directData pair1821 pair0023 1821 23 34 1 7 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query1821
    pair_query0023 holo_map034 holo_dim1 holo_nums1 entry_holo1_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 0 23 45 1 1 10 8 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query2479 ordered_query1586 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0408 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 23 0 45 35 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2502 ordered_query0045 First066Data.first066_mixed_map035
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 0 23 37 35 2 17 1 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3015 ordered_query1578 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 45 23 0 37 1 1 18 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3038 ordered_query0037
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0720 (by decide +kernel) )) scalar057_05)

theorem coefficient_1821_0090 :
    rowColumnCheck integerGrams directData pair1821 90 = true :=
  row_decoded_column integerGrams directData pair1821 pair0090 90 pair_query0090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair0090 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821
    pair0090 37 45 1 24 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1821.permutations pair_query0090.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1821 pair0090 1821 90 34 1 7 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1821 pair_query0090 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 1 24 45 9 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2480 ordered_query1653 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 24 1 45 43 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2503 ordered_query0112 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 45 1 24 37 43 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3016 ordered_query1645 mixed_map043
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 24 1 37 9 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3039 ordered_query0104 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_1821_0156 :
    rowColumnCheck integerGrams directData pair1821 156 = true :=
  row_decoded_column integerGrams directData pair1821 pair0156 156 pair_query0156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair0156 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821
    pair0156 37 45 2 25 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1821.permutations pair_query0156.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1821 pair0156 1821 156 34 1 7 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1821 pair_query0156 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 2 25 45 137 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2481 ordered_query1720 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 25 2 45 171 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2504 ordered_query0179 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 45 2 25 37 171 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3017 ordered_query1712 mixed_map171
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 25 2 37 137 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3040 ordered_query0171 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_1821_0221 :
    rowColumnCheck integerGrams directData pair1821 221 = true :=
  row_decoded_column integerGrams directData pair1821 pair0221 221 pair_query0221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair0221 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821
    pair0221 37 45 3 26 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1821.permutations pair_query0221.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1821 pair0221 1821 221 34 1 7 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1821 pair_query0221 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 3 26 45 129 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2482 ordered_query1787 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 26 3 45 163 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2505 ordered_query0246 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 45 3 26 37 163 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3018 ordered_query1779 mixed_map163
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 26 3 37 129 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3041 ordered_query0238 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_1821_0285 :
    rowColumnCheck integerGrams directData pair1821 285 = true :=
  row_decoded_column integerGrams directData pair1821 pair0285 285 pair_query0285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair0285 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821
    pair0285 37 45 4 27 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1821.permutations pair_query0285.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1821 pair0285 1821 285 34 1 7 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1821 pair_query0285 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 4 27 45 5 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2483 ordered_query1854 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 27 4 45 39 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2506 ordered_query0313 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 45 4 27 37 39 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3019 ordered_query1846 mixed_map039
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 27 4 37 5 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3042 ordered_query0305 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_1821_0528 :
    rowColumnCheck integerGrams directData pair1821 528 = true :=
  row_decoded_column integerGrams directData pair1821 pair0528 528 pair_query0528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair0528 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821
    pair0528 37 45 8 28 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1821.permutations pair_query0528.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1821 pair0528 1821 528 34 1 7 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1821 pair_query0528 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 8 28 45 69 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2487 ordered_query1921 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 28 8 45 103 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2507 ordered_query0581 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 45 8 28 37 103 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3023 ordered_query1913 mixed_map103
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 28 8 37 69 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3043 ordered_query0573 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_1821_0755 :
    rowColumnCheck integerGrams directData pair1821 755 = true :=
  row_decoded_column integerGrams directData pair1821 pair0755 755 pair_query0755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair0755 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821
    pair0755 37 45 12 29 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1821.permutations pair_query0755.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1821 pair0755 1821 755 34 1 7 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1821 pair_query0755 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 12 29 45 65 2 10 6 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2491 ordered_query1988 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0286 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 29 12 45 99 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2508 ordered_query0849 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0126 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 45 12 29 37 99 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3027 ordered_query1980 mixed_map099
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 29 12 37 65 2 15 1 28 1 1 3321887894432609402906495490
    3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3044 ordered_query0841 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0421 (by decide +kernel) )) scalar057_04)

theorem coefficient_1821_0966 :
    rowColumnCheck integerGrams directData pair1821 966 = true :=
  row_decoded_column integerGrams directData pair1821 pair0966 966 pair_query0966.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair0966 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821 pair0966 37 45 16 30 0 0 0 0 0 pair_query1821.permutations pair_query0966.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1821 pair0966 1821 966 34 1 7 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1821 pair_query0966 holo_map034 holo_dim1 holo_nums1 entry_holo1_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    16 30 45 3 2 10 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2495 ordered_query2055 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 30 16 45 33 2 10 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2509 ordered_query1117 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0289 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 16 30 37 33 2 18 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3031 ordered_query2047
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 30 16 37 3 2 18 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3045 ordered_query1109 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0505 (by decide +kernel) )) scalar065_10)

theorem coefficient_1821_1017 :
    rowColumnCheck integerGrams directData pair1821 1017 = true :=
  row_decoded_column integerGrams directData pair1821 pair1017 1017 pair_query1017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair1017 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821 pair1017 37 45 17 31 0 0 0 0 0 pair_query1821.permutations pair_query1017.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1821 pair1017 1821 1017 34 1 7 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1821 pair_query1017 holo_map034 holo_dim1 holo_nums1 entry_holo1_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 17 31 45 11 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2496 ordered_query2122 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 31 17 45 41 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2510 ordered_query1184 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 17 31 37 41 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3032 ordered_query2114
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 31 17 37 11 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3046 ordered_query1176 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1821_1067 :
    rowColumnCheck integerGrams directData pair1821 1067 = true :=
  row_decoded_column integerGrams directData pair1821 pair1067 1067 pair_query1067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair1067 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821 pair1067 37 45 18 32 0 0 0 0 0 pair_query1821.permutations pair_query1067.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1821 pair1067 1821 1067 34 1 7 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1821 pair_query1067 holo_map034 holo_dim1 holo_nums1 entry_holo1_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 18 32 45 139 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2497 ordered_query2189 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 32 18 45 169 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2511 ordered_query1251 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 18 32 37 169 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3033 ordered_query2181
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 32 18 37 139 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3047 ordered_query1243 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1821_1116 :
    rowColumnCheck integerGrams directData pair1821 1116 = true :=
  row_decoded_column integerGrams directData pair1821 pair1116 1116 pair_query1116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair1116 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821 pair1116 37 45 19 33 0 0 0 0 0 pair_query1821.permutations pair_query1116.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1821 pair1116 1821 1116 34 1 7 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1821 pair_query1116 holo_map034 holo_dim1 holo_nums1 entry_holo1_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 19 33 45 131 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2498 ordered_query2256 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 33 19 45 161 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2512 ordered_query1318 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 19 33 37 161 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3034 ordered_query2248
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 33 19 37 131 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3048 ordered_query1310 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1821_1164 :
    rowColumnCheck integerGrams directData pair1821 1164 = true :=
  row_decoded_column integerGrams directData pair1821 pair1164 1164 pair_query1164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair1164 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821 pair1164 37 45 20 34 0 0 0 0 0 pair_query1821.permutations pair_query1164.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1821 pair1164 1821 1164 34 1 7 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1821 pair_query1164 holo_map034 holo_dim1 holo_nums1 entry_holo1_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 20 34 45 7 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2499 ordered_query2323 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 34 20 45 37 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2513 ordered_query1385 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 20 34 37 37 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3035 ordered_query2315
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 34 20 37 7 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3049 ordered_query1377 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1821_1211 :
    rowColumnCheck integerGrams directData pair1821 1211 = true :=
  row_decoded_column integerGrams directData pair1821 pair1211 1211 pair_query1211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair1211 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821 pair1211 37 45 21 35 0 0 0 0 0 pair_query1821.permutations pair_query1211.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1821 pair1211 1821 1211 34 1 7 15 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1821 pair_query1211 holo_map034 holo_dim1 holo_nums1 entry_holo1_0155 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 21 35 45 71 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2500 ordered_query2390 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 35 21 45 101 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2514 ordered_query1452 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 21 35 37 101 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3036 ordered_query2382
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 35 21 37 71 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3050 ordered_query1444 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1821_1257 :
    rowColumnCheck integerGrams directData pair1821 1257 = true :=
  row_decoded_column integerGrams directData pair1821 pair1257 1257 pair_query1257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair1257 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821 pair1257 37 45 22 36 0 0 0 0 0 pair_query1821.permutations pair_query1257.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1821 pair1257 1821 1257 34 1 7 16 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1821 pair_query1257 holo_map034 holo_dim1 holo_nums1 entry_holo1_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 22 36 45 67 3 7 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2501 ordered_query2457 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 36 22 45 97 3 7 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2515 ordered_query1519 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 22 36 37 97 3 12 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3037 ordered_query2449
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 36 22 37 67 3 12 2 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3051 ordered_query1511 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0218 (by decide +kernel) )) scalar065_10)

theorem coefficient_1821_1821 :
    rowColumnCheck integerGrams directData pair1821 1821 = true :=
  row_decoded_column integerGrams directData pair1821 pair1821 1821 pair_query1821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair1821 23865452385123749400000000000 16 4 (216693743492077617554804555540 +
    ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1821 pair1821 37 45 37 45 216693743492077617554804555540 (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520) pair_query1821.permutations
    pair_query1821.permutations (row_hnum_of_cached_queries integerGrams directData pair1821 pair1821 1821 1821 34 1 7 7 20 1 1 216693743492077617554804555540 216693743492077617554804555540 _ _ IntegerQuarticData.holo1 pair_query1821
    pair_query1821 holo_map034 holo_dim1 holo_nums1 entry_holo1_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 37 45 45 0 0 37 45 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520)
    IntegerQuarticData.mixed0 ordered_query2516 ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2524 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 45 37 45 34 1 7 7 40 1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1 ordered_query2524 ordered_query2524 First066Data.first066_mixed_map034
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 37 45 37 34 1 17 17 40 1 1 61196694236783576917137692000
    61196694236783576917137692000 IntegerQuarticData.mixed1 ordered_query3052 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0697 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 45 45 37 37 0 0 45 37 67 1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0 ordered_query3060 ordered_query2516
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3052 (by decide +kernel) )) scalar057_06)

theorem coefficient_1821_2004 :
    rowColumnCheck integerGrams directData pair1821 2004 = true :=
  row_decoded_column integerGrams directData pair1821 pair2004 2004 pair_query2004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair2004 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821 pair2004 37 45 44 46 0 0 0 0 0 pair_query1821.permutations pair_query2004.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1821 pair2004 1821 2004 34 1 7 17 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1821 pair_query2004 holo_map034 holo_dim1 holo_nums1 entry_holo1_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 44 46 45 2 1 7 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2523 ordered_query3127 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0317 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 46 44 45 32 1 7 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2525 ordered_query2993 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 44 46 37 32 1 27 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3059 ordered_query3119
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 46 44 37 2 1 27 17 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3061 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1097 (by decide +kernel) )) scalar065_10)

theorem coefficient_1821_2076 :
    rowColumnCheck integerGrams directData pair1821 2076 = true :=
  row_decoded_column integerGrams directData pair1821 pair2076 2076 pair_query2076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair2076 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1821 pair2076 37 45 47 55 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1821.permutations
    pair_query2076.permutations (row_hnum_of_cached_queries integerGrams directData pair1821 pair2076 1821 2076 34 1 7 8 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1821
    pair_query2076 holo_map034 holo_dim1 holo_nums1 entry_holo1_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 47 55 45 16 1 30 28 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2526 ordered_query3730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1228 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 55 47 45 50 2 24 20 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2534 ordered_query3194
    First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0692 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 47 55 37 50 2 25 21 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3062 ordered_query3722 First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0721 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 55 47 37 16 1 38 20 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3070 ordered_query3186 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1540 (by decide +kernel) )) scalar057_01)

theorem coefficient_1821_2189 :
    rowColumnCheck integerGrams directData pair1821 2189 = true :=
  row_decoded_column integerGrams directData pair1821 pair2189 2189 pair_query2189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair2189 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821 pair2189 37 45 54 56 0 0 0 0 0 pair_query1821.permutations pair_query2189.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1821 pair2189 1821 2189 34 1 7 18 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1821 pair_query2189 holo_map034 holo_dim1 holo_nums1 entry_holo1_0158 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 54 56 45 18 2 24 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2533 ordered_query3797 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 56 54 45 48 2 24 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2535 ordered_query3663 First066Data.first066_mixed_map048
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0695 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 54 56 37 48 2 26 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query3069 ordered_query3789 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 56
    54 37 18 2 26 21 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3071 ordered_query3655 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0749 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_1821_2231 :
    rowColumnCheck integerGrams directData pair1821 2231 = true :=
  row_decoded_column integerGrams directData pair1821 pair2231 2231 pair_query2231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair2231 23865452385123749400000000000 0 (-4) (211145684620858219051584194430 +
    ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1821 pair2231 37 45 57 65 211145684620858219051584194430 (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130) pair_query1821.permutations
    pair_query2231.permutations (row_hnum_of_cached_queries integerGrams directData pair1821 pair2231 1821 2231 34 1 7 9 20 1 1 211145684620858219051584194430 211145684620858219051584194430 _ _ IntegerQuarticData.holo1 pair_query1821
    pair_query2231 holo_map034 holo_dim1 holo_nums1 entry_holo1_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 57 65 45 17 1 20 38 40 (-1) (-1) (-15069161286069250453264301130)
    (-15069161286069250453264301130) IntegerQuarticData.mixed1 ordered_query2536 ordered_query4400 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0838 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 65 57 45 51 2 20 24 28 (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2 ordered_query2544 ordered_query3864
    First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0584 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 57 65 37 51 2 21 25 28 (-1) (-1)
    (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2 ordered_query3072 ordered_query4392 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0613 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 65 57 37 17 1 28 30 40 (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
    ordered_query3080 ordered_query3856 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1150 (by decide +kernel) )) scalar057_01)

theorem coefficient_1821_2274 :
    rowColumnCheck integerGrams directData pair1821 2274 = true :=
  row_decoded_column integerGrams directData pair1821 pair2274 2274 pair_query2274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1821 pair2274 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1821 pair2274 37 45 64 66 0 0 0 0 0 pair_query1821.permutations pair_query2274.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1821 pair2274 1821 2274 34 1 7 19 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1821 pair_query2274 holo_map034 holo_dim1 holo_nums1 entry_holo1_0159 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 64 66 45 19 2 20 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2543 ordered_query4467 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 66 64 45 49 2 20 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2545 ordered_query4333 First066Data.first066_mixed_map049
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0587 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 64 66 37 49 2 22 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2
    ordered_query3079 ordered_query4459 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 66
    64 37 19 2 22 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3081 ordered_query4325 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0641 (by decide +kernel)
    )) scalar065_10)

theorem coefficient_1822_0030 :
    rowColumnCheck integerGrams directData pair1822 30 = true :=
  row_decoded_column integerGrams directData pair1822 pair0030 30 pair_query0030.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0030 23865452385123749400000000000 0 4 ((-4375064988034342296894599400) +
    ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1822 pair0030 37 46 0 30 (-4375064988034342296894599400) (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670) pair_query1822.permutations
    pair_query0030.permutations (row_hnum_of_cached_queries integerGrams directData pair1822 pair0030 1822 30 32 1 7 0 20 1 1 (-4375064988034342296894599400) (-4375064988034342296894599400) _ _ IntegerQuarticData.holo1 pair_query1822
    pair_query0030 holo_map032 holo_dim1 holo_nums1 entry_holo1_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 0 30 46 1 1 10 9 40 1 1 (-35964312992178502628690843850) (-35964312992178502628690843850)
    IntegerQuarticData.mixed1 ordered_query2479 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0409 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 37 30 0 46 33 2 10 0 28 1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query2509 ordered_query0046 First066Data.first066_mixed_map033
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 0 30 37 33 2 17 1 28 1 1 (-9808475202645393100055769540)
    (-9808475202645393100055769540) IntegerQuarticData.mixed2 ordered_query3082 ordered_query2047 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0477 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 30 0 37 1 1 19 0 40 1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1 ordered_query3112 ordered_query0037
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0760 (by decide +kernel) )) scalar057_05)

theorem coefficient_1822_0097 :
    rowColumnCheck integerGrams directData pair1822 97 = true :=
  row_decoded_column integerGrams directData pair1822 pair0097 97 pair_query0097.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0097 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822
    pair0097 37 46 1 31 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1822.permutations pair_query0097.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1822 pair0097 1822 97 32 1 7 1 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0097 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 1 31 46 9 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2480 ordered_query2123 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 31 1 46 41 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2510 ordered_query0113 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 1 31 37 41 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3083
    ordered_query2114 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 31 1 37 9 2 16 1 28 1
    1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3113 ordered_query0104 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_1822_0163 :
    rowColumnCheck integerGrams directData pair1822 163 = true :=
  row_decoded_column integerGrams directData pair1822 pair0163 163 pair_query0163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0163 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822
    pair0163 37 46 2 32 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1822.permutations pair_query0163.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1822 pair0163 1822 163 32 1 7 2 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0163 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 2 32 46 137 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2481 ordered_query2190 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 32 2 46 169 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2511 ordered_query0180 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 2 32 37 169 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3084
    ordered_query2181 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 32 2 37 137 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3114 ordered_query0171 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_1822_0228 :
    rowColumnCheck integerGrams directData pair1822 228 = true :=
  row_decoded_column integerGrams directData pair1822 pair0228 228 pair_query0228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0228 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822
    pair0228 37 46 3 33 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1822.permutations pair_query0228.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1822 pair0228 1822 228 32 1 7 3 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0228 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 3 33 46 129 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2482 ordered_query2257 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 33 3 46 161 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2512 ordered_query0247 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 3 33 37 161 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3085
    ordered_query2248 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 33 3 37 129 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3115 ordered_query0238 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_1822_0292 :
    rowColumnCheck integerGrams directData pair1822 292 = true :=
  row_decoded_column integerGrams directData pair1822 pair0292 292 pair_query0292.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0292 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822
    pair0292 37 46 4 34 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1822.permutations pair_query0292.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1822 pair0292 1822 292 32 1 7 4 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0292 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 4 34 46 5 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2483 ordered_query2324 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 34 4 46 37 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2513 ordered_query0314 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 4 34 37 37 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3086
    ordered_query2315 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 34 4 37 5 2 16 1 28 1
    1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3116 ordered_query0305 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_1822_0535 :
    rowColumnCheck integerGrams directData pair1822 535 = true :=
  row_decoded_column integerGrams directData pair1822 pair0535 535 pair_query0535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0535 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822
    pair0535 37 46 8 35 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1822.permutations pair_query0535.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1822 pair0535 1822 535 32 1 7 5 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0535 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 8 35 46 69 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2487 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 35 8 46 101 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2514 ordered_query0582 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 8 35 37 101 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3090
    ordered_query2382 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 35 8 37 69 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3117 ordered_query0573 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_1822_0762 :
    rowColumnCheck integerGrams directData pair1822 762 = true :=
  row_decoded_column integerGrams directData pair1822 pair0762 762 pair_query0762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0762 23865452385123749400000000000 0 4 ((-103216738485707153712623738520) +
    (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822
    pair0762 37 46 12 36 (-103216738485707153712623738520) 3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490 pair_query1822.permutations pair_query0762.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1822 pair0762 1822 762 32 1 7 6 20 1 1 (-103216738485707153712623738520) (-103216738485707153712623738520) _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0762 holo_map032
    holo_dim1 holo_nums1 entry_holo1_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 12 36 46 65 2 10 7 28 1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
    ordered_query2491 ordered_query2458 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 36 12 46 97 3 7 0 18 1 1
    553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3 ordered_query2515 ordered_query0850 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 12 36 37 97 3 11 2 18 1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3 ordered_query3094
    ordered_query2449 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 36 12 37 65 2 16 1 28
    1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2 ordered_query3118 ordered_query0841 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0449
    (by decide +kernel) )) scalar057_04)

theorem coefficient_1822_0959 :
    rowColumnCheck integerGrams directData pair1822 959 = true :=
  row_decoded_column integerGrams directData pair1822 pair0959 959 pair_query0959.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair0959 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822 pair0959 37 46 16 23 0 0 0 0 0 pair_query1822.permutations pair_query0959.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1822 pair0959 1822 959 32 1 7 10 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1822 pair_query0959 holo_map032 holo_dim1 holo_nums1 entry_holo1_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    16 23 46 3 2 10 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2495 ordered_query1587 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 23 16 46 35 2 10 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2502 ordered_query1118 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0288 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 16 23 37 35 2 19 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3098 ordered_query1578
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 23 16 37 3 2 19 1 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3105 ordered_query1109 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0533 (by decide +kernel) )) scalar065_10)

theorem coefficient_1822_1010 :
    rowColumnCheck integerGrams directData pair1822 1010 = true :=
  row_decoded_column integerGrams directData pair1822 pair1010 1010 pair_query1010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1010 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822 pair1010 37 46 17 24 0 0 0 0 0 pair_query1822.permutations pair_query1010.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1822 pair1010 1822 1010 32 1 7 11 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1010 holo_map032 holo_dim1 holo_nums1 entry_holo1_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 17 24 46 11 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2496 ordered_query1654 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 24 17 46 43 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2503 ordered_query1185 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 17 24 37 43 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3099 ordered_query1645 mixed_map043 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 24 17 37 11 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3106 ordered_query1176 mixed_map011
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_1822_1060 :
    rowColumnCheck integerGrams directData pair1822 1060 = true :=
  row_decoded_column integerGrams directData pair1822 pair1060 1060 pair_query1060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1060 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822 pair1060 37 46 18 25 0 0 0 0 0 pair_query1822.permutations pair_query1060.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1822 pair1060 1822 1060 32 1 7 12 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1060 holo_map032 holo_dim1 holo_nums1 entry_holo1_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 18 25 46 139 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2497 ordered_query1721 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 25 18 46 171 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2504 ordered_query1252 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 18 25 37 171 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3100 ordered_query1712 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 25 18 37 139 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3107 ordered_query1243 mixed_map139
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_1822_1109 :
    rowColumnCheck integerGrams directData pair1822 1109 = true :=
  row_decoded_column integerGrams directData pair1822 pair1109 1109 pair_query1109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1109 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822 pair1109 37 46 19 26 0 0 0 0 0 pair_query1822.permutations pair_query1109.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1822 pair1109 1822 1109 32 1 7 13 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1109 holo_map032 holo_dim1 holo_nums1 entry_holo1_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 19 26 46 131 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2498 ordered_query1788 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 26 19 46 163 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2505 ordered_query1319 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 19 26 37 163 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3101 ordered_query1779 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 26 19 37 131 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3108 ordered_query1310 mixed_map131
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

theorem coefficient_1822_1157 :
    rowColumnCheck integerGrams directData pair1822 1157 = true :=
  row_decoded_column integerGrams directData pair1822 pair1157 1157 pair_query1157.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1822 pair1157 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1822 pair1157 37 46 20 27 0 0 0 0 0 pair_query1822.permutations pair_query1157.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1822 pair1157 1822 1157 32 1 7 14 20 1 (-1) 0 0 _ _ IntegerQuarticData.holo1 pair_query1822 pair_query1157 holo_map032 holo_dim1 holo_nums1 entry_holo1_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    37 20 27 46 7 3 7 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2499 ordered_query1855 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0131 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 37 27 20 46 39 3 7 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2506 ordered_query1386 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0131 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 20 27 37 39 3 13 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3102 ordered_query1846 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 27 20 37 7 3 13 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3109 ordered_query1377 mixed_map007
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0236 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
