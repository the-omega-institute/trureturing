/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch006
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch006.coefficient_0938_1446
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0938_1446 :
    rowColumnCheck integerGrams directData pair0938 1446 = true :=
  row_decoded_column integerGrams directData pair0938 pair1446 1446 pair_query1446.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair1446 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0938 pair1446 15 53 26 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0938.permutations
    pair_query1446.permutations (row_hnum_of_cached_queries integerGrams directData pair0938 pair1446 938 1446 145 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0938
    pair_query1446 holo_map145 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 55 53 98 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1031 ordered_query3738 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    55 26 53 243 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1060 ordered_query1795 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 26 55 15 243 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3577
    ordered_query3700 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 55 26 15 98 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3606 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0938_1706 :
    rowColumnCheck integerGrams directData pair0938 1706 = true :=
  row_decoded_column integerGrams directData pair0938 pair1706 1706 pair_query1706.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair1706 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0938 pair1706 15 53 33 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0938.permutations
    pair_query1706.permutations (row_hnum_of_cached_queries integerGrams directData pair0938 pair1706 938 1706 145 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0938
    pair_query1706 holo_map145 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 33 56 53 96 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1038 ordered_query3805 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 56 33 53 241 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1061 ordered_query2264 mixed_map241 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 33 56 15 241 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3584 ordered_query3767 mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    56 33 15 96 2 6 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3607 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0181 (by decide +kernel) )) scalar063_05)

theorem coefficient_0938_1836 :
    rowColumnCheck integerGrams directData pair0938 1836 = true :=
  row_decoded_column integerGrams directData pair0938 pair1836 1836 pair_query1836.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair1836 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0938 pair1836 15 53 37 60 0 0 0 0 0 pair_query0938.permutations pair_query1836.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0938 pair1836 938 1836 145 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0938 pair_query1836 holo_map145 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    15 37 60 53 193 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1042 ordered_query4073 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 60 37 53 80 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1065 ordered_query2532 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 37 60 15 80 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3588 ordered_query4035
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 60 37 15 193 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3611 ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0938_1864 :
    rowColumnCheck integerGrams directData pair0938 1864 = true :=
  row_decoded_column integerGrams directData pair0938 pair1864 1864 pair_query1864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair1864 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0938
    pair1864 15 53 38 59 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0938.permutations pair_query1864.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0938 pair1864 938 1864 145 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0938 pair_query1864 holo_map145
    holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 38 59 53 201 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1043 ordered_query4006 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 59 38 53 88 3 4 16 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1064 ordered_query2599 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 38 59 15 88 3 15 9 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3589 ordered_query3968
    mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 59 38 15 201 3 15 9 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3610 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0938_1891 :
    rowColumnCheck integerGrams directData pair0938 1891 = true :=
  row_decoded_column integerGrams directData pair0938 pair1891 1891 pair_query1891.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair1891 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0938 pair1891 15 53 39 58 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0938.permutations
    pair_query1891.permutations (row_hnum_of_cached_queries integerGrams directData pair0938 pair1891 938 1891 145 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0938
    pair_query1891 holo_map145 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 39 58 53 73 3 4 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1044 ordered_query3939 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    58 39 53 216 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1063 ordered_query2666 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 39 58 15 216 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3590 ordered_query3901 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    58 39 15 73 3 15 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3609 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0938_1917 :
    rowColumnCheck integerGrams directData pair0938 1917 = true :=
  row_decoded_column integerGrams directData pair0938 pair1917 1917 pair_query1917.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0938 pair1917 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0938 pair1917 15 53 40 57 0 0 0 0 0 pair_query0938.permutations pair_query1917.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0938 pair1917 938 1917 145 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0938 pair_query1917 holo_map145 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    15 40 57 53 65 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1045 ordered_query3872 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 57 40 53 208 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1062 ordered_query2733 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 40 57 15 208 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3591 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 57 40 15 65 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3608 ordered_query2695 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0939_0939 :
    rowColumnCheck integerGrams directData pair0939 939 = true :=
  row_decoded_column integerGrams directData pair0939 pair0939 939 pair_query0939.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0939 pair0939 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0939
    pair0939 15 54 15 54 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0939.permutations pair_query0939.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0939 pair0939 939 939 211 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0939 pair_query0939 holo_map211 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 54 54 0 0 15 54 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 54 15 54 211 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1059 ordered_query1059 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 15 54 15 211 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3633 ordered_query3633 mixed_map211
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 15 15 0 0 54 15 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3672 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3633 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0939_1136 :
    rowColumnCheck integerGrams directData pair0939 1136 = true :=
  row_decoded_column integerGrams directData pair0939 pair1136 1136 pair_query1136.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0939 pair1136 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0939
    pair1136 15 54 19 53 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0939.permutations pair_query1136.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0939 pair1136 939 1136 211 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0939 pair_query1136 holo_map211
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 19 53 54 66 2 4 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1024 ordered_query3605 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 19 54 145 2 4 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1058 ordered_query1327 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 19 53 15 145 2 14 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3637 ordered_query3566
    mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 53 19 15 66 2 15 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3671 ordered_query1288 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) )) scalar036_00)

theorem coefficient_0939_1271 :
    rowColumnCheck integerGrams directData pair0939 1271 = true :=
  row_decoded_column integerGrams directData pair0939 pair1271 1271 pair_query1271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0939 pair1271 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0939
    pair1271 15 54 22 50 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0939.permutations pair_query1271.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0939 pair1271 939 1271 211 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0939 pair_query1271 holo_map211
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 50 54 130 2 4 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1027 ordered_query3404 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 22 54 81 2 4 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1055 ordered_query1528 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0117
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 22 50 15 81 2 14 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3640 ordered_query3365 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 50 22 15 130 2 15 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3668 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) )) scalar036_00)

theorem coefficient_0940_0940 :
    rowColumnCheck integerGrams directData pair0940 940 = true :=
  row_decoded_column integerGrams directData pair0940 pair0940 940 pair_query0940.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0940 pair0940 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0940
    pair0940 15 55 15 55 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0940.permutations pair_query0940.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0940 pair0940 940 940 243 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0940 pair_query0940 holo_map243 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 55 55 0 0 15 55 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 55 15 55 243 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1060 ordered_query1060 mixed_map243 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 15 55 15 243 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3700 ordered_query3700 mixed_map243
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 55 15 15 0 0 55 15 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3740 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3700 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0940_1444 :
    rowColumnCheck integerGrams directData pair0940 1444 = true :=
  row_decoded_column integerGrams directData pair0940 pair1444 1444 pair_query1444.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0940 pair1444 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0940
    pair1444 15 55 26 53 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0940.permutations pair_query1444.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0940 pair1444 940 1444 243 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0940 pair_query1444 holo_map243
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 26 53 55 98 2 4 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1031 ordered_query3606 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 26 55 145 2 4 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1058 ordered_query1797 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 26 53 15 145 2 15 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3711 ordered_query3566
    mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 53 26 15 98 2 15 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3738 ordered_query1757 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) )) scalar036_00)

theorem coefficient_0940_1558 :
    rowColumnCheck integerGrams directData pair0940 1558 = true :=
  row_decoded_column integerGrams directData pair0940 pair1558 1558 pair_query1558.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0940 pair1558 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0940
    pair1558 15 55 29 50 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0940.permutations pair_query1558.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0940 pair1558 940 1558 243 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0940 pair_query1558 holo_map243
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 50 55 162 2 4 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1034 ordered_query3405 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50 29 55 81 2 4 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1055 ordered_query1998 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 29 50 15 81 2 15 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3714 ordered_query3365 mixed_map081
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 50 29 15 162 2 15 13 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3735 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) )) scalar036_00)

theorem coefficient_0941_0941 :
    rowColumnCheck integerGrams directData pair0941 941 = true :=
  row_decoded_column integerGrams directData pair0941 pair0941 941 pair_query0941.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0941 pair0941 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0941
    pair0941 15 56 15 56 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0941.permutations pair_query0941.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0941 pair0941 941 941 241 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0941 pair_query0941 holo_map241 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 56 56 0 0 15 56 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 56 15 56 241 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1061 ordered_query1061 mixed_map241 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 15 56 15 241 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3767 ordered_query3767 mixed_map241
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 56 15 15 0 0 56 15 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3808 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3767 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0941_1703 :
    rowColumnCheck integerGrams directData pair0941 1703 = true :=
  row_decoded_column integerGrams directData pair0941 pair1703 1703 pair_query1703.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0941 pair1703 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0941
    pair1703 15 56 33 53 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0941.permutations pair_query1703.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0941 pair1703 941 1703 241 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0941 pair_query1703 holo_map241
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 33 53 56 96 2 4 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1038 ordered_query3607 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53
    33 56 145 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1058 ordered_query2267 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 33 53 15 145 2 16 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3785
    ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 53 33 15 96 2 15 13 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3805 ordered_query2226 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0433 (by decide +kernel) )) scalar036_00)

theorem coefficient_0941_1796 :
    rowColumnCheck integerGrams directData pair0941 1796 = true :=
  row_decoded_column integerGrams directData pair0941 pair1796 1796 pair_query1796.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0941 pair1796 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0941
    pair1796 15 56 36 50 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0941.permutations pair_query1796.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0941 pair1796 941 1796 241 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0941 pair_query1796 holo_map241
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36 50 56 160 2 4 6 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1041 ordered_query3406 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 50
    36 56 81 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1055 ordered_query2468 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 36 50 15 81 2 16 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3788
    ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 50 36 15 160 2 15 13 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3802 ordered_query2427 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0433 (by decide +kernel) )) scalar036_00)

theorem coefficient_0942_0258 :
    rowColumnCheck integerGrams directData pair0942 258 = true :=
  row_decoded_column integerGrams directData pair0942 pair0258 258 pair_query0258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0942 pair0258 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0942
    pair0258 15 57 3 63 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0942.permutations pair_query0258.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0942 pair0258 942 258 208 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0942 pair_query0258 holo_map208
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 63 57 64 1 13 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1008 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0539 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 63 3 57 144 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1068 ordered_query0258 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 3 63 15 144 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3822
    ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 3 15 64 1 9 3 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3882 ordered_query0216 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0363
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0942_0503 :
    rowColumnCheck integerGrams directData pair0942 503 = true :=
  row_decoded_column integerGrams directData pair0942 pair0503 503 pair_query0503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0942 pair0503 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0942 pair0503 15 57 7 62 0 0 0 0 0 pair_query0942.permutations pair_query0503.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0942 pair0503 942 503 208 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0942 pair_query0503 holo_map208 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7
    62 57 68 1 33 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1012 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1339 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 62 7 57 148 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1067 ordered_query0526 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 7 62 15 148 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3826 ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 7 15 68 1 9 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3881 ordered_query0484 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0383 (by decide +kernel) )) scalar065_10)

theorem coefficient_0942_0732 :
    rowColumnCheck integerGrams directData pair0942 732 = true :=
  row_decoded_column integerGrams directData pair0942 pair0732 732 pair_query0732.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0942 pair0732 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0942 pair0732 15 57 11 61 0 0 0 0 0 pair_query0942.permutations pair_query0732.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0942 pair0732 942 732 208 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0942 pair_query0732 holo_map208 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 61 57 4 1 33 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1339 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 61 11 57 212 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1066 ordered_query0794 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 11 61 15 212 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3830 ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 11 15 4 1 9 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3880 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0383 (by decide +kernel) )) scalar065_10)

theorem coefficient_0942_0786 :
    rowColumnCheck integerGrams directData pair0942 786 = true :=
  row_decoded_column integerGrams directData pair0942 pair0786 786 pair_query0786.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0942 pair0786 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0942
    pair0786 15 57 12 60 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0942.permutations pair_query0786.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0942 pair0786 942 786 208 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0942 pair_query0786 holo_map208
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 60 57 128 1 13 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1017 ordered_query4077 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0539 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 60 12 57 80 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1065 ordered_query0861 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 12 60 15 80 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3831
    ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 60 12 15 128 1 9 3 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3879 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0363
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0942_0839 :
    rowColumnCheck integerGrams directData pair0942 839 = true :=
  row_decoded_column integerGrams directData pair0942 pair0839 839 pair_query0839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0942 pair0839 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0942 pair0839 15 57 13 59 0 0 0 0 0 pair_query0942.permutations pair_query0839.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0942 pair0839 942 839 208 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0942 pair_query0839 holo_map208 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    13 59 57 136 1 33 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query4010 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1339 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 59 13 57 88 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1064 ordered_query0928 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 13 59 15 88 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3832 ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 59 13 15 136 1 9 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3878 ordered_query0886
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0383 (by decide +kernel) )) scalar065_10)

theorem coefficient_0942_0891 :
    rowColumnCheck integerGrams directData pair0942 891 = true :=
  row_decoded_column integerGrams directData pair0942 pair0891 891 pair_query0891.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0942 pair0891 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0942 pair0891 15 57 14 58 0 0 0 0 0 pair_query0942.permutations pair_query0891.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0942 pair0891 942 891 208 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0942 pair_query0891 holo_map208 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    14 58 57 8 1 33 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query3943 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1339 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 58 14 57 216 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1063 ordered_query0995 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 14 58 15 216 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3833 ordered_query3901 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 58 14 15 8 1 9 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3877 ordered_query0953 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0383 (by decide +kernel) )) scalar065_10)

theorem coefficient_0942_0942 :
    rowColumnCheck integerGrams directData pair0942 942 = true :=
  row_decoded_column integerGrams directData pair0942 pair0942 942 pair_query0942.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0942 pair0942 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0942 pair0942 15 57 15 57 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0942.permutations
    pair_query0942.permutations (row_hnum_of_cached_queries integerGrams directData pair0942 pair0942 942 942 208 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0942
    pair_query0942 holo_map208 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 57 57 0 0 15 57 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1020 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1062 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 57 15 57 208 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1062 ordered_query1062 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 15 57 15 208 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3834 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57
    57 15 15 0 0 57 15 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3876 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3834 (by decide +kernel) )) scalar036_03)

theorem coefficient_0942_1913 :
    rowColumnCheck integerGrams directData pair0942 1913 = true :=
  row_decoded_column integerGrams directData pair0942 pair1913 1913 pair_query1913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0942 pair1913 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0942 pair1913 15 57 40 53 0 0 0 0 0 pair_query0942.permutations pair_query1913.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0942 pair1913 942 1913 208 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0942 pair_query1913 holo_map208 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    40 53 57 65 2 4 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1045 ordered_query3608 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 53 40 57 145 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1058 ordered_query2737 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 40 53 15 145 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3859 ordered_query3566 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 53 40 15 65 2 24 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3872
    ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )) scalar065_10)

theorem coefficient_0942_1985 :
    rowColumnCheck integerGrams directData pair0942 1985 = true :=
  row_decoded_column integerGrams directData pair0942 pair1985 1985 pair_query1985.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0942 pair1985 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0942 pair1985 15 57 43 50 0 0 0 0 0 pair_query0942.permutations pair_query1985.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0942 pair1985 942 1985 208 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0942 pair_query1985 holo_map208 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    43 50 57 129 2 4 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1048 ordered_query3407 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 50 43 57 81 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1055 ordered_query2938 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 43 50 15 81 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3862 ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 50 43 15 129 2 24 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3869 ordered_query2896 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )) scalar065_10)

theorem coefficient_0943_0194 :
    rowColumnCheck integerGrams directData pair0943 194 = true :=
  row_decoded_column integerGrams directData pair0943 pair0194 194 pair_query0194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0943 pair0194 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0943 pair0194 15 58 2 63 0 0 0 0 0 pair_query0943.permutations pair_query0194.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0943 pair0194 943 194 216 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0943 pair_query0194 holo_map216 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 2
    63 58 72 2 19 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1007 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 63 2 58 144 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1068 ordered_query0192 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 2 63 15 144 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3888 ordered_query4236
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 63 2 15 72 2 7 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3949 ordered_query0149 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0204 (by decide +kernel) )) scalar065_10)

theorem coefficient_0943_0443 :
    rowColumnCheck integerGrams directData pair0943 443 = true :=
  row_decoded_column integerGrams directData pair0943 pair0443 443 pair_query0443.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0943 pair0443 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0943
    pair0443 15 58 6 62 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0943.permutations pair_query0443.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0943 pair0443 943 443 216 3 4 6 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0943 pair_query0443
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 62 58 76 2 27 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1011 ordered_query4212 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    62 6 58 148 3 6 3 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1067 ordered_query0460 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 6 62 15 148 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3892
    ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 62 6 15 76 2 7 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3948 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0218
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0943_0676 :
    rowColumnCheck integerGrams directData pair0943 676 = true :=
  row_decoded_column integerGrams directData pair0943 pair0676 676 pair_query0676.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0943 pair0676 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0943 pair0676 15 58 10 61 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0943.permutations
    pair_query0676.permutations (row_hnum_of_cached_queries integerGrams directData pair0943 pair0676 943 676 216 3 4 5 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0943
    pair_query0676 holo_map216 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 61 58 12 2 27 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1015 ordered_query4145 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    61 10 58 212 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1066 ordered_query0728 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 10 61 15 212 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3896 ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58
    61 10 15 12 2 7 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3947 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0218 (by decide +kernel) )) scalar056_02)

theorem coefficient_0943_0785 :
    rowColumnCheck integerGrams directData pair0943 785 = true :=
  row_decoded_column integerGrams directData pair0943 pair0785 785 pair_query0785.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0943 pair0785 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0943 pair0785 15 58 12 59 0 0 0 0 0 pair_query0943.permutations pair_query0785.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0943 pair0785 943 785 216 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0943 pair_query0785 holo_map216 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    12 59 58 128 1 13 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query4011 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0549 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 59 12 58 88 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1064 ordered_query0862 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 12 59 15 88 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3898 ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 59 12 15 128 1 39 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3945 ordered_query0819
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1563 (by decide +kernel) )) scalar065_10)

theorem coefficient_0943_0840 :
    rowColumnCheck integerGrams directData pair0943 840 = true :=
  row_decoded_column integerGrams directData pair0943 pair0840 840 pair_query0840.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0943 pair0840 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0943
    pair0840 15 58 13 60 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0943.permutations pair_query0840.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0943 pair0840 943 840 216 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0943 pair_query0840
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 60 58 136 1 33 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1018 ordered_query4078 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    60 13 58 80 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1065 ordered_query0929 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 13 60 15 80 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3899 ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 58 60 13 15 136 1 29 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3946 ordered_query0886 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1183 (by decide +kernel) )) scalar036_01)

theorem coefficient_0943_0890 :
    rowColumnCheck integerGrams directData pair0943 890 = true :=
  row_decoded_column integerGrams directData pair0943 pair0890 890 pair_query0890.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0943 pair0890 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0943 pair0890 15 58 14 57 0 0 0 0 0 pair_query0943.permutations pair_query0890.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0943 pair0890 943 890 216 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0943 pair_query0890 holo_map216 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    14 57 58 8 1 33 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1019 ordered_query3877 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 57 14 58 208 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1062 ordered_query0996 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 14 57 15 208 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3900 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 57 14 15 8 1 19 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3943 ordered_query0953 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0783 (by decide +kernel) )) scalar065_10)

theorem coefficient_0943_0943 :
    rowColumnCheck integerGrams directData pair0943 943 = true :=
  row_decoded_column integerGrams directData pair0943 pair0943 943 pair_query0943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0943 pair0943 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0943
    pair0943 15 58 15 58 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0943.permutations pair_query0943.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0943 pair0943 943 943 216 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0943 pair_query0943 holo_map216
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 58 58 0 0 15 58 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 58
    15 58 216 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1063 ordered_query1063 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 15 58 15 216 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3901
    ordered_query3901 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 15 15 0 0 58 15 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3944 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3901 (by decide +kernel) )) scalar056_13)

theorem coefficient_0943_1886 :
    rowColumnCheck integerGrams directData pair0943 1886 = true :=
  row_decoded_column integerGrams directData pair0943 pair1886 1886 pair_query1886.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0943 pair1886 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0943 pair1886 15 58 39 53 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0943.permutations
    pair_query1886.permutations (row_hnum_of_cached_queries integerGrams directData pair0943 pair1886 943 1886 216 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0943
    pair_query1886 holo_map216 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 39 53 58 73 3 4 15 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1044 ordered_query3609 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    53 39 58 145 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1058 ordered_query2671 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 39 53 15 145 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3925
    ordered_query3566 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 53 39 15 73 3 16 9 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3939 ordered_query2628 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0943_1984 :
    rowColumnCheck integerGrams directData pair0943 1984 = true :=
  row_decoded_column integerGrams directData pair0943 pair1984 1984 pair_query1984.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0943 pair1984 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0943
    pair1984 15 58 43 49 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0943.permutations pair_query1984.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0943 pair1984 943 1984 216 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0943 pair_query1984
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 49 58 129 2 4 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1048 ordered_query3341 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    49 43 58 89 3 4 15 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1054 ordered_query2939 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 43 49 15 89 3 16 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3929
    ordered_query3298 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 49 43 15 129 2 27 13 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3935 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0944_0129 :
    rowColumnCheck integerGrams directData pair0944 129 = true :=
  row_decoded_column integerGrams directData pair0944 pair0129 129 pair_query0129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0944 pair0129 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0944 pair0129 15 59 1 63 0 0 0 0 0 pair_query0944.permutations pair_query0129.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0944 pair0129 944 129 88 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0944 pair_query0129 holo_map088 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 1 63
    59 200 2 19 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1006 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 63 1 59 144 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1068 ordered_query0126 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 1 63 15 144 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3954 ordered_query4236
    First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 63 1 15 200 2 7 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4016 ordered_query0082 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0204 (by decide +kernel) )) scalar065_10)

theorem coefficient_0944_0382 :
    rowColumnCheck integerGrams directData pair0944 382 = true :=
  row_decoded_column integerGrams directData pair0944 pair0382 382 pair_query0382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0944 pair0382 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0944 pair0382 15 59 5 62 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0944.permutations
    pair_query0382.permutations (row_hnum_of_cached_queries integerGrams directData pair0944 pair0382 944 382 88 3 4 6 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0944
    pair_query0382 holo_map088 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 62 59 204 2 27 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1010 ordered_query4213 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    62 5 59 148 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1067 ordered_query0394 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 5 62 15 148 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3958
    ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 62 5 15 204 2 7 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4015 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0218
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0944_0619 :
    rowColumnCheck integerGrams directData pair0944 619 = true :=
  row_decoded_column integerGrams directData pair0944 pair0619 619 pair_query0619.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0944 pair0619 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0944
    pair0619 15 59 9 61 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0944.permutations pair_query0619.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0944 pair0619 944 619 88 3 4 5 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0944 pair_query0619 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 61 59 140 2 27 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1014 ordered_query4146 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 61 9 59 212 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1066 ordered_query0662 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 9 61 15 212 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3962 ordered_query4102
    mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 61 9 15 140 2 7 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4014 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0218 (by decide +kernel) )) scalar056_06)

theorem coefficient_0944_0784 :
    rowColumnCheck integerGrams directData pair0944 784 = true :=
  row_decoded_column integerGrams directData pair0944 pair0784 784 pair_query0784.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0944 pair0784 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0944 pair0784 15 59 12 58 0 0 0 0 0 pair_query0944.permutations pair_query0784.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0944 pair0784 944 784 88 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0944 pair_query0784 holo_map088 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 58
    59 128 1 13 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1017 ordered_query3945 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0559 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 58 12 59 216 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1063 ordered_query0863 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 12 58 15 216 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3965 ordered_query3901 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 58 12 15 128 1 29 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4011 ordered_query0819
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1163 (by decide +kernel) )) scalar065_10)

theorem coefficient_0944_0837 :
    rowColumnCheck integerGrams directData pair0944 837 = true :=
  row_decoded_column integerGrams directData pair0944 pair0837 837 pair_query0837.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0944 pair0837 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0944 pair0837 15 59 13 57 0 0 0 0 0 pair_query0944.permutations pair_query0837.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0944 pair0837 944 837 88 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0944 pair_query0837 holo_map088 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 57
    59 136 1 33 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1018 ordered_query3878 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 57 13 59 208 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1062 ordered_query0930 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 13 57 15 208 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3966 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 57 13 15 136 1 19 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4010 ordered_query0886
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0783 (by decide +kernel) )) scalar065_10)

theorem coefficient_0944_0893 :
    rowColumnCheck integerGrams directData pair0944 893 = true :=
  row_decoded_column integerGrams directData pair0944 pair0893 893 pair_query0893.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0944 pair0893 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0944
    pair0893 15 59 14 60 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0944.permutations pair_query0893.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0944 pair0893 944 893 88 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0944 pair_query0893 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 60 59 8 1 33 39 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1019 ordered_query4079 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 60 14 59 80 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1065 ordered_query0997 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 14 60 15 80 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3967
    ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 60 14 15 8 1 29 23 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4013 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1183
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0944_0944 :
    rowColumnCheck integerGrams directData pair0944 944 = true :=
  row_decoded_column integerGrams directData pair0944 pair0944 944 pair_query0944.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0944 pair0944 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0944
    pair0944 15 59 15 59 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0944.permutations pair_query0944.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0944 pair0944 944 944 88 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0944 pair_query0944 holo_map088 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 59 59 0 0 15 59 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 59 15 59 88 3 4 4 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1064 ordered_query1064 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 15 59 15 88 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3968 ordered_query3968 mixed_map088
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 59 15 15 0 0 59 15 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4012 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3968 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0944_1858 :
    rowColumnCheck integerGrams directData pair0944 1858 = true :=
  row_decoded_column integerGrams directData pair0944 pair1858 1858 pair_query1858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0944 pair1858 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0944
    pair1858 15 59 38 53 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0944.permutations pair_query1858.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0944 pair1858 944 1858 88 3 4 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0944 pair_query1858 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 38 53 59 201 3 4 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1043 ordered_query3610 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 53 38 59 145 2 4 23 28 1
    1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1058 ordered_query2605 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 38 53 15 145 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3991 ordered_query3566
    mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 53 38 15 201 3 16 9 18 1 (-1)
    (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4006 ordered_query2561 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0944_1983 :
    rowColumnCheck integerGrams directData pair0944 1983 = true :=
  row_decoded_column integerGrams directData pair0944 pair1983 1983 pair_query1983.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0944 pair1983 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0944 pair1983 15 59 43 48 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0944.permutations
    pair_query1983.permutations (row_hnum_of_cached_queries integerGrams directData pair0944 pair1983 944 1983 88 3 4 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0944
    pair_query1983 holo_map088 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 43 48 59 129 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1048 ordered_query3275 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    48 43 59 217 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1053 ordered_query2940 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 43 48 15 217 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3996 ordered_query3231 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59
    48 43 15 129 2 26 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4001 ordered_query2896 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0741 (by decide +kernel) )) scalar056_02)

theorem coefficient_0945_0063 :
    rowColumnCheck integerGrams directData pair0945 63 = true :=
  row_decoded_column integerGrams directData pair0945 pair0063 63 pair_query0063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair0063 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0945 pair0063 15 60 0 63 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0945.permutations
    pair_query0063.permutations (row_hnum_of_cached_queries integerGrams directData pair0945 pair0063 945 63 80 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0945
    pair_query0063 holo_map080 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 0 63 60 192 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1005 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    63 0 60 144 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1068 ordered_query0060 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 0 63 15 144 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query4020 ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 60 63 0 15 192 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query4083 ordered_query0015 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) )) scalar063_04)

theorem coefficient_0945_0320 :
    rowColumnCheck integerGrams directData pair0945 320 = true :=
  row_decoded_column integerGrams directData pair0945 pair0320 320 pair_query0320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair0320 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0945 pair0320 15 60 4 62 0 0 0 0 0 pair_query0945.permutations pair_query0320.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0945 pair0320 945 320 80 2 4 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0945 pair_query0320 holo_map080 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4
    62 60 196 2 25 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query4214 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 62 4 60 148 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1067 ordered_query0328 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 4 62 15 148 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4024 ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 62 4 15 196 2 7 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query4082 ordered_query0283 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_0945_0561 :
    rowColumnCheck integerGrams directData pair0945 561 = true :=
  row_decoded_column integerGrams directData pair0945 pair0561 561 pair_query0561.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair0561 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0945 pair0561 15 60 8 61 0 0 0 0 0 pair_query0945.permutations pair_query0561.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0945 pair0561 945 561 80 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0945 pair_query0561 holo_map080 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8
    61 60 132 2 25 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query4147 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0716 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 61 8 60 212 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1066 ordered_query0596 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 8 61 15 212 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4028 ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 61 8 15 132 2 7 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4081 ordered_query0551 mixed_map132
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0216 (by decide +kernel) )) scalar065_10)

theorem coefficient_0945_0783 :
    rowColumnCheck integerGrams directData pair0945 783 = true :=
  row_decoded_column integerGrams directData pair0945 pair0783 783 pair_query0783.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair0783 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0945 pair0783 15 60 12 57 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0945.permutations
    pair_query0783.permutations (row_hnum_of_cached_queries integerGrams directData pair0945 pair0783 945 783 80 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0945
    pair_query0783 holo_map080 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 12 57 60 128 1 13 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1017 ordered_query3879 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    57 12 60 208 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1062 ordered_query0864 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 12 57 15 208 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query4032
    ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 57 12 15 128 1 19 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query4077 ordered_query0819 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0763
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0945_0838 :
    rowColumnCheck integerGrams directData pair0945 838 = true :=
  row_decoded_column integerGrams directData pair0945 pair0838 838 pair_query0838.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair0838 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0945 pair0838 15 60 13 58 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0945.permutations
    pair_query0838.permutations (row_hnum_of_cached_queries integerGrams directData pair0945 pair0838 945 838 80 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0945
    pair_query0838 holo_map080 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 13 58 60 136 1 33 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1018 ordered_query3946 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 58 13 60 216 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1063 ordered_query0931 mixed_map216
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 13 58 15 216 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4033 ordered_query3901 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 60 58 13 15 136 1 39 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4078 ordered_query0886 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1583 (by decide +kernel) )) scalar063_00)

theorem coefficient_0945_0892 :
    rowColumnCheck integerGrams directData pair0945 892 = true :=
  row_decoded_column integerGrams directData pair0945 pair0892 892 pair_query0892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair0892 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0945 pair0892 15 60 14 59 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0945.permutations
    pair_query0892.permutations (row_hnum_of_cached_queries integerGrams directData pair0945 pair0892 945 892 80 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0945
    pair_query0892 holo_map080 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 14 59 60 8 1 33 29 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1019 ordered_query4013 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    59 14 60 88 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1064 ordered_query0998 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 14 59 15 88 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query4034
    ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 59 14 15 8 1 39 23 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query4079 ordered_query0953 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1583
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0945_0945 :
    rowColumnCheck integerGrams directData pair0945 945 = true :=
  row_decoded_column integerGrams directData pair0945 pair0945 945 pair_query0945.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair0945 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0945
    pair0945 15 60 15 60 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0945.permutations pair_query0945.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0945 pair0945 945 945 80 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0945 pair_query0945 holo_map080 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 60 60 0 0 15 60 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1020
    ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 60 15 60 80 2 4 4 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1065 ordered_query1065 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0116 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 15 60 15 80 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query4035
    ordered_query4035 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 15 15 0 0 60 15 67
    1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query4080 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4035 (by decide +kernel) )) scalar063_06)

theorem coefficient_0945_1285 :
    rowColumnCheck integerGrams directData pair0945 1285 = true :=
  row_decoded_column integerGrams directData pair0945 pair1285 1285 pair_query1285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair1285 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0945 pair1285 15 60 22 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0945.permutations
    pair_query1285.permutations (row_hnum_of_cached_queries integerGrams directData pair0945 pair1285 945 1285 80 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0945
    pair_query1285 holo_map080 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 22 64 60 130 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1027 ordered_query4348 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    64 22 60 210 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1069 ordered_query1534 mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 22 64 15 210 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4042
    ordered_query4303 mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 64 22 15 130 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4084 ordered_query1489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0945_1573 :
    rowColumnCheck integerGrams directData pair0945 1573 = true :=
  row_decoded_column integerGrams directData pair0945 pair1573 1573 pair_query1573.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair1573 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0945 pair1573 15 60 29 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0945.permutations
    pair_query1573.permutations (row_hnum_of_cached_queries integerGrams directData pair0945 pair1573 945 1573 80 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0945
    pair_query1573 holo_map080 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 29 65 60 162 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1034 ordered_query4415 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    65 29 60 242 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1070 ordered_query2003 mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 29 65 15 242 4 3 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4049
    ordered_query4370 mixed_map242 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 65 29 15 162 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4085 ordered_query1958 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0945_1812 :
    rowColumnCheck integerGrams directData pair0945 1812 = true :=
  row_decoded_column integerGrams directData pair0945 pair1812 1812 pair_query1812.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair1812 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0945 pair1812 15 60 36 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0945.permutations
    pair_query1812.permutations (row_hnum_of_cached_queries integerGrams directData pair0945 pair1812 945 1812 80 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0945
    pair_query1812 holo_map080 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 36 66 60 160 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1041 ordered_query4482 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 15 66 36 60 240 4 0 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1071 ordered_query2472 First066Data.first066_mixed_map240
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 36 66 15 240 4 3 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4056 ordered_query4437 First066Data.first066_mixed_map240 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0023 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 60 66 36 15 160 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4086 ordered_query2427
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_0945_1829 :
    rowColumnCheck integerGrams directData pair0945 1829 = true :=
  row_decoded_column integerGrams directData pair0945 pair1829 1829 pair_query1829.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair1829 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0945 pair1829 15 60 37 53 0 0 0 0 0 pair_query0945.permutations pair_query1829.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0945 pair1829 945 1829 80 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0945 pair_query1829 holo_map080 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    37 53 60 193 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1042 ordered_query3611 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 53 37 60 145 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1058 ordered_query2539 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 37 53 15 145 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4057 ordered_query3566 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 53 37 15 193 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4073
    ordered_query2494 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0945_1938 :
    rowColumnCheck integerGrams directData pair0945 1938 = true :=
  row_decoded_column integerGrams directData pair0945 pair1938 1938 pair_query1938.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair1938 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0945 pair1938 15 60 41 52 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0945.permutations
    pair_query1938.permutations (row_hnum_of_cached_queries integerGrams directData pair0945 pair1938 945 1938 80 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0945
    pair_query1938 holo_map080 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 41 52 60 197 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1046 ordered_query3544 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    52 41 60 149 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1057 ordered_query2807 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 41 52 15 149 3 16 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4061
    ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 52 41 15 197 3 16 12 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4072 ordered_query2762 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0945_1962 :
    rowColumnCheck integerGrams directData pair0945 1962 = true :=
  row_decoded_column integerGrams directData pair0945 pair1962 1962 pair_query1962.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair1962 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0945
    pair1962 15 60 42 51 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0945.permutations pair_query1962.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0945 pair1962 945 1962 80 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0945 pair_query1962 holo_map080 holo_dim2
    holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 42 51 60 133 3 6 15 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1047
    ordered_query3477 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 51 42 60 213 3 6 15 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1056 ordered_query2874 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 42 51 15 213 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4062 ordered_query3432
    mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 51 42 15 133 3 16 12 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4071 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )) scalar063_01)

theorem coefficient_0945_1982 :
    rowColumnCheck integerGrams directData pair0945 1982 = true :=
  row_decoded_column integerGrams directData pair0945 pair1982 1982 pair_query1982.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0945 pair1982 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0945 pair1982 15 60 43 47 0 0 0 0 0 pair_query0945.permutations pair_query1982.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0945 pair1982 945 1982 80 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0945 pair_query1982 holo_map080 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    43 47 60 129 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1048 ordered_query3209 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 47 43 60 209 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1052 ordered_query2941 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 43 47 15 209 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4063 ordered_query3164 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 47 43 15 129 2 25 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4067 ordered_query2896 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )) scalar065_10)

theorem coefficient_0946_0257 :
    rowColumnCheck integerGrams directData pair0946 257 = true :=
  row_decoded_column integerGrams directData pair0946 pair0257 257 pair_query0257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0946 pair0257 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0946 pair0257 15 61 3 62 0 0 0 0 0 pair_query0946.permutations pair_query0257.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0946 pair0257 946 257 212 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0946 pair_query0257 holo_map212 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3
    62 61 64 1 13 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0549 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 62 3 61 148 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1067 ordered_query0262 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 3 62 15 148 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4090 ordered_query4169 mixed_map148 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 62 3 15 64 1 39 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4149 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1563 (by decide +kernel) )) scalar065_10)

theorem coefficient_0946_0504 :
    rowColumnCheck integerGrams directData pair0946 504 = true :=
  row_decoded_column integerGrams directData pair0946 pair0504 504 pair_query0504.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0946 pair0504 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0946
    pair0504 15 61 7 63 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0946.permutations pair_query0504.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0946 pair0504 946 504 212 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0946 pair_query0504
    holo_map212 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 7 63 61 68 1 33 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1012 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1359 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    63 7 61 144 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1068 ordered_query0530 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 7 63 15 144 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4094 ordered_query4236 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 63 7 15 68 1 29 23 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4150 ordered_query0484 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1183 (by decide +kernel) )) scalar036_01)

theorem coefficient_0946_0560 :
    rowColumnCheck integerGrams directData pair0946 560 = true :=
  row_decoded_column integerGrams directData pair0946 pair0560 560 pair_query0560.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0946 pair0560 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0946 pair0560 15 61 8 60 0 0 0 0 0 pair_query0946.permutations pair_query0560.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0946 pair0560 946 560 212 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0946 pair_query0560 holo_map212 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 8
    60 61 132 2 25 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1013 ordered_query4081 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 60 8 61 80 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1065 ordered_query0597 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 8 60 15 80 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4095 ordered_query4035
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 60 8 15 132 2 16 20 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query4147 ordered_query0551 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )) scalar065_10)

theorem coefficient_0946_0617 :
    rowColumnCheck integerGrams directData pair0946 617 = true :=
  row_decoded_column integerGrams directData pair0946 pair0617 617 pair_query0617.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0946 pair0617 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0946
    pair0617 15 61 9 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0946.permutations pair_query0617.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0946 pair0617 946 617 212 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0946 pair_query0617
    holo_map212 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 9 59 61 140 2 27 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1014 ordered_query4014 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    59 9 61 88 3 4 5 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1064 ordered_query0664 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 9 59 15 88 3 13 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4096
    ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 59 9 15 140 2 16 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4146 ordered_query0618 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0946_0673 :
    rowColumnCheck integerGrams directData pair0946 673 = true :=
  row_decoded_column integerGrams directData pair0946 pair0673 673 pair_query0673.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0946 pair0673 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0946 pair0673 15 61 10 58 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0946.permutations
    pair_query0673.permutations (row_hnum_of_cached_queries integerGrams directData pair0946 pair0673 946 673 212 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0946
    pair_query0673 holo_map212 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 10 58 61 12 2 27 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1015 ordered_query3947 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    58 10 61 216 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1063 ordered_query0731 mixed_map216 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 10 58 15 216 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4097 ordered_query3901 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61
    58 10 15 12 2 16 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4145 ordered_query0685 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0470 (by decide +kernel) )) scalar056_02)

theorem coefficient_0946_0728 :
    rowColumnCheck integerGrams directData pair0946 728 = true :=
  row_decoded_column integerGrams directData pair0946 pair0728 728 pair_query0728.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0946 pair0728 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0946 pair0728 15 61 11 57 0 0 0 0 0 pair_query0946.permutations pair_query0728.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0946 pair0728 946 728 212 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0946 pair_query0728 holo_map212 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    11 57 61 4 1 33 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1016 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1329 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 57 11 61 208 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1062 ordered_query0798 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 11 57 15 208 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4098 ordered_query3834 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 11 15 4 1 19 23 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query4144 ordered_query0752 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0783 (by decide +kernel) )) scalar065_10)

theorem coefficient_0946_0946 :
    rowColumnCheck integerGrams directData pair0946 946 = true :=
  row_decoded_column integerGrams directData pair0946 pair0946 946 pair_query0946.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0946 pair0946 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0946
    pair0946 15 61 15 61 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0946.permutations pair_query0946.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0946 pair0946 946 946 212 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0946 pair_query0946 holo_map212
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 15 61 61 0 0 15 61 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1020 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 61
    15 61 212 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1066 ordered_query1066 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 15 61 15 212 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4102
    ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 61 15 15 0 0 61 15 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4148 ordered_query1020 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4102 (by decide +kernel) )) scalar056_13)

theorem coefficient_0946_1912 :
    rowColumnCheck integerGrams directData pair0946 1912 = true :=
  row_decoded_column integerGrams directData pair0946 pair1912 1912 pair_query1912.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0946 pair1912 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0946
    pair1912 15 61 40 52 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0946.permutations pair_query1912.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0946 pair1912 946 1912 212 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0946 pair_query1912
    holo_map212 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 40 52 61 65 2 4 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1045 ordered_query3545 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    52 40 61 149 3 6 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1057 ordered_query2741 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 40 52 15 149 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4127
    ordered_query3499 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 52 40 15 65 2 27 13 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4139 ordered_query2695 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0946_1961 :
    rowColumnCheck integerGrams directData pair0946 1961 = true :=
  row_decoded_column integerGrams directData pair0946 pair1961 1961 pair_query1961.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0946 pair1961 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0946 pair1961 15 61 42 50 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0946.permutations
    pair_query1961.permutations (row_hnum_of_cached_queries integerGrams directData pair0946 pair1961 946 1961 212 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0946
    pair_query1961 holo_map212 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 42 50 61 133 3 6 14 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1047 ordered_query3411 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    50 42 61 81 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1055 ordered_query2875 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 42 50 15 81 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4129
    ordered_query3365 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 50 42 15 133 3 17 12 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4137 ordered_query2829 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0947_0256 :
    rowColumnCheck integerGrams directData pair0947 256 = true :=
  row_decoded_column integerGrams directData pair0947 pair0256 256 pair_query0256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0947 pair0256 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0947 pair0256 15 62 3 61 0 0 0 0 0 pair_query0947.permutations pair_query0256.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0947 pair0256 947 256 148 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0947 pair_query0256 holo_map148 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 3 61
    62 64 1 13 39 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1008 ordered_query4149 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0559 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 61 3 62 212 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1066 ordered_query0263 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 3 61 15 212 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4157 ordered_query4102 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 61 3 15 64 1 29 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4215 ordered_query0216 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1163 (by decide +kernel) )) scalar065_10)

theorem coefficient_0947_0318 :
    rowColumnCheck integerGrams directData pair0947 318 = true :=
  row_decoded_column integerGrams directData pair0947 pair0318 318 pair_query0318.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0947 pair0318 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0947 pair0318 15 62 4 60 0 0 0 0 0 pair_query0947.permutations pair_query0318.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0947 pair0318 947 318 148 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0947 pair_query0318 holo_map148 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 4 60
    62 196 2 25 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1009 ordered_query4082 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0707 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 15 60 4 62 80 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1065 ordered_query0330 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 4 60 15 80 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4158 ordered_query4035
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 60 4 15 196 2 16 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4214 ordered_query0283 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0468 (by decide +kernel) )) scalar065_10)

theorem coefficient_0947_0379 :
    rowColumnCheck integerGrams directData pair0947 379 = true :=
  row_decoded_column integerGrams directData pair0947 pair0379 379 pair_query0379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0947 pair0379 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0947 pair0379 15 62 5 59 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0947.permutations
    pair_query0379.permutations (row_hnum_of_cached_queries integerGrams directData pair0947 pair0379 947 379 148 3 6 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0947
    pair_query0379 holo_map148 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 5 59 62 204 2 27 7 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1010 ordered_query4015 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15
    59 5 62 88 3 4 6 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1064 ordered_query0397 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 5 59 15 88 3 12 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4159
    ordered_query3968 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 59 5 15 204 2 16 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4213 ordered_query0350 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0947_0439 :
    rowColumnCheck integerGrams directData pair0947 439 = true :=
  row_decoded_column integerGrams directData pair0947 pair0439 439 pair_query0439.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0947 pair0439 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0947
    pair0439 15 62 6 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0947.permutations pair_query0439.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0947 pair0439 947 439 148 3 6 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0947 pair_query0439 holo_map148
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 6 58 62 76 2 27 7 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1011 ordered_query3948 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0763 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 15 58 6 62 216 3 4 6 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1063 ordered_query0464 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 6 58 15 216 3 12 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4160 ordered_query3901
    mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 58 6 15 76 2 16 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4212 ordered_query0417 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0470 (by decide +kernel) )) scalar056_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
