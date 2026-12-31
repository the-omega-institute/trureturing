/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First014/Proofs/ColumnBatches/Batch003.coefficient_0862_1019
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0862_1019 :
    rowColumnCheck integerGrams directData pair0862 1019 = true :=
  row_decoded_column integerGrams directData pair0862 pair1019 1019 pair_query1019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair1019 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0862 pair1019 14 29 17 33 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0862.permutations
    pair_query1019.permutations (row_hnum_of_cached_queries integerGrams directData pair0862 pair1019 862 1019 170 2 4 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0862
    pair_query1019 holo_map170 holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 17 33 29 194 3 3 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0955 ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    33 17 29 104 3 3 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0971 ordered_query1168 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 17 33 14 104 3 15 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1960
    ordered_query2225 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 33 17 14 194 3 15 10 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1976 ordered_query1153 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0862_1065 :
    rowColumnCheck integerGrams directData pair0862 1065 = true :=
  row_decoded_column integerGrams directData pair0862 pair1065 1065 pair_query1065.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair1065 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0862 pair1065 14 29 18 30 0 0 0 0 0 pair_query0862.permutations pair_query1065.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0862 pair1065 862 1065 170 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0862 pair_query1065 holo_map170 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    14 18 30 29 66 2 3 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0956 ordered_query2039 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 30 18 29 232 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0968 ordered_query1235 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 18 30 14 232 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1961 ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 30 18 14 66 2 21 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1973 ordered_query1220 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )) scalar065_10)

theorem coefficient_0862_1114 :
    rowColumnCheck integerGrams directData pair0862 1114 = true :=
  row_decoded_column integerGrams directData pair0862 pair1114 1114 pair_query1114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair1114 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0862
    pair1114 14 29 19 31 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0862.permutations pair_query1114.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0862 pair1114 862 1114 170 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0862 pair_query1114 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 19 31 29 74 3 3 16 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0957 ordered_query2106 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 31 19 29 224 3 3 16 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0969 ordered_query1302 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 19 31 14 224 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1962 ordered_query2091
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 31 19 14 74 3 15 10 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1974 ordered_query1287 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) )) scalar063_01)

theorem coefficient_0862_1878 :
    rowColumnCheck integerGrams directData pair0862 1878 = true :=
  row_decoded_column integerGrams directData pair0862 pair1878 1878 pair_query1878.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair1878 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0862 pair1878 14 29 39 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0862.permutations
    pair_query1878.permutations (row_hnum_of_cached_queries integerGrams directData pair0862 pair1878 862 1878 170 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0862
    pair_query1878 holo_map170 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 39 45 29 65 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0977 ordered_query3044 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    45 39 29 235 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0983 ordered_query2642 mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 39 45 14 235 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1982
    ordered_query3029 mixed_map235 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 45 39 14 65 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1988 ordered_query2627 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0862_2113 :
    rowColumnCheck integerGrams directData pair0862 2113 = true :=
  row_decoded_column integerGrams directData pair0862 pair2113 2113 pair_query2113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair2113 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0862 pair2113 14 29 49 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0862.permutations
    pair_query2113.permutations (row_hnum_of_cached_queries integerGrams directData pair0862 pair2113 862 2113 170 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0862
    pair_query2113 holo_map170 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 49 55 29 81 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0987 ordered_query3714 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    55 49 29 251 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0993 ordered_query3312 mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 49 55 14 251 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1992
    ordered_query3699 mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 55 49 14 81 2 6 12 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1998 ordered_query3297 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0180
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0862_2248 :
    rowColumnCheck integerGrams directData pair0862 2248 = true :=
  row_decoded_column integerGrams directData pair0862 pair2248 2248 pair_query2248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0862 pair2248 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0862 pair2248 14 29 59 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0862.permutations
    pair_query2248.permutations (row_hnum_of_cached_queries integerGrams directData pair0862 pair2248 862 2248 170 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0862
    pair_query2248 holo_map170 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 59 65 29 80 2 3 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0997 ordered_query4384 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0099 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 65 59 29 250 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1003 ordered_query3982 mixed_map250 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 59 65 14 250 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2002 ordered_query4369 mixed_map250 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29
    65 59 14 80 2 6 12 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2008 ordered_query3967 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0180 (by decide +kernel) )) scalar063_05)

theorem coefficient_0863_0167 :
    rowColumnCheck integerGrams directData pair0863 167 = true :=
  row_decoded_column integerGrams directData pair0863 pair0167 167 pair_query0167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair0167 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0863
    pair0167 14 30 2 36 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0863.permutations pair_query0167.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0863 pair0167 863 167 232 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0863 pair_query0167 holo_map232
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 36 30 64 1 12 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0940 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 36 2 30 168 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0974 ordered_query0164 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 2 36 14 168 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2012
    ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 2 14 64 1 6 2 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2046 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0242
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0863_0416 :
    rowColumnCheck integerGrams directData pair0863 416 = true :=
  row_decoded_column integerGrams directData pair0863 pair0416 416 pair_query0416.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair0416 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0863 pair0416 14 30 6 35 0 0 0 0 0 pair_query0863.permutations pair_query0416.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0863 pair0416 863 416 232 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0863 pair_query0416 holo_map232 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6
    35 30 68 1 32 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1296 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 35 6 30 172 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0973 ordered_query0432 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 6 35 14 172 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2016 ordered_query2359 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 6 14 68 1 6 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2045 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0863_0649 :
    rowColumnCheck integerGrams directData pair0863 649 = true :=
  row_decoded_column integerGrams directData pair0863 pair0649 649 pair_query0649.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair0649 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0863 pair0649 14 30 10 34 0 0 0 0 0 pair_query0863.permutations pair_query0649.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0863 pair0649 863 649 232 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0863 pair_query0649 holo_map232 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    10 34 30 4 1 32 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1296 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 34 10 30 236 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0972 ordered_query0700 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 10 34 14 236 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2020 ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 10 14 4 1 6 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2044 ordered_query0684 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0262 (by decide +kernel) )) scalar065_10)

theorem coefficient_0863_0758 :
    rowColumnCheck integerGrams directData pair0863 758 = true :=
  row_decoded_column integerGrams directData pair0863 pair0758 758 pair_query0758.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair0758 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0863
    pair0758 14 30 12 32 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0863.permutations pair_query0758.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0863 pair0758 863 758 232 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0863 pair_query0758 holo_map232
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 32 30 136 1 13 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0950 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 32 12 30 96 2 3 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0970 ordered_query0834 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 12 32 14 96 2 10 12 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2022
    ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0292 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 12 14 136 1 6 3 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2042 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0243
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0863_0813 :
    rowColumnCheck integerGrams directData pair0863 813 = true :=
  row_decoded_column integerGrams directData pair0863 pair0813 813 pair_query0813.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair0813 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0863 pair0813 14 30 13 33 0 0 0 0 0 pair_query0863.permutations pair_query0813.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0863 pair0813 863 813 232 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0863 pair_query0813 holo_map232 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    13 33 30 128 1 23 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0936 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 33 13 30 104 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0971 ordered_query0901 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 13 33 14 104 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2023 ordered_query2225 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 13 14 128 1 6 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2043 ordered_query0885
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0273 (by decide +kernel) )) scalar065_10)

theorem coefficient_0863_0863 :
    rowColumnCheck integerGrams directData pair0863 863 = true :=
  row_decoded_column integerGrams directData pair0863 pair0863 863 pair_query0863.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair0863 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0863 pair0863 14 30 14 30 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0863.permutations
    pair_query0863.permutations (row_hnum_of_cached_queries integerGrams directData pair0863 pair0863 863 863 232 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0863
    pair_query0863 holo_map232 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 30 30 0 0 14 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0952 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0968 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 30 14 30 232 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0968 ordered_query0968 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 14 30 14 232 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2024 ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    30 14 14 0 0 30 14 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2040 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2024 (by decide +kernel) )) scalar036_03)

theorem coefficient_0863_0916 :
    rowColumnCheck integerGrams directData pair0863 916 = true :=
  row_decoded_column integerGrams directData pair0863 pair0916 916 pair_query0916.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair0916 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0863 pair0916 14 30 15 31 0 0 0 0 0 pair_query0863.permutations pair_query0916.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0863 pair0916 863 916 232 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0863 pair_query0916 holo_map232 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    15 31 30 8 1 23 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0936 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 31 15 30 224 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0969 ordered_query1035 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 15 31 14 224 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2025 ordered_query2091 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 15 14 8 1 6 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041 ordered_query1019 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0273 (by decide +kernel) )) scalar065_10)

theorem coefficient_0863_1064 :
    rowColumnCheck integerGrams directData pair0863 1064 = true :=
  row_decoded_column integerGrams directData pair0863 pair1064 1064 pair_query1064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair1064 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0863 pair1064 14 30 18 29 0 0 0 0 0 pair_query0863.permutations pair_query1064.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0863 pair1064 863 1064 232 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0863 pair_query1064 holo_map232 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    18 29 30 66 2 3 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0956 ordered_query1973 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0105 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 29 18 30 170 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0967 ordered_query1236 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 18 29 14 170 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2028 ordered_query1957 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 29 18 14 66 2 24 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2039
    ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) )) scalar065_10)

theorem coefficient_0863_1246 :
    rowColumnCheck integerGrams directData pair0863 1246 = true :=
  row_decoded_column integerGrams directData pair0863 pair1246 1246 pair_query1246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0863 pair1246 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0863 pair1246 14 30 22 25 0 0 0 0 0 pair_query0863.permutations pair_query1246.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0863 pair1246 863 1246 232 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0863 pair_query1246 holo_map232 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    22 25 30 138 2 4 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0960 ordered_query1705 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 25 22 30 98 2 3 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0963 ordered_query1504 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 22 25 14 98 2 24 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2032 ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0684 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 25 22 14 138 2 24 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2035 ordered_query1488 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )) scalar065_10)

theorem coefficient_0864_0231 :
    rowColumnCheck integerGrams directData pair0864 231 = true :=
  row_decoded_column integerGrams directData pair0864 pair0231 231 pair_query0231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0231 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0864 pair0231 14 31 3 36 0 0 0 0 0 pair_query0864.permutations pair_query0231.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0864 pair0231 864 231 224 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0231 holo_map224 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 3
    36 31 72 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0941 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 36 3 31 168 2 4 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0974 ordered_query0232 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 3 36 14 168 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2080 ordered_query2426
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 3 14 72 2 4 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2113 ordered_query0215 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0864_0476 :
    rowColumnCheck integerGrams directData pair0864 476 = true :=
  row_decoded_column integerGrams directData pair0864 pair0476 476 pair_query0476.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0476 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0864 pair0476 14 31 7 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0864.permutations
    pair_query0476.permutations (row_hnum_of_cached_queries integerGrams directData pair0864 pair0476 864 476 224 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0864
    pair_query0476 holo_map224 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 35 31 76 2 26 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0945 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    35 7 31 172 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0973 ordered_query0500 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 7 35 14 172 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2084
    ordered_query2359 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 35 7 14 76 2 4 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2112 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0864_0705 :
    rowColumnCheck integerGrams directData pair0864 705 = true :=
  row_decoded_column integerGrams directData pair0864 pair0705 705 pair_query0705.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0705 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0864
    pair0705 14 31 11 34 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0864.permutations pair_query0705.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0864 pair0705 864 705 224 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0705
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 34 31 12 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0949 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    34 11 31 236 3 6 4 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0972 ordered_query0768 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 11 34 14 236 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2088
    ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 11 14 12 2 4 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2111 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0864_0759 :
    rowColumnCheck integerGrams directData pair0864 759 = true :=
  row_decoded_column integerGrams directData pair0864 pair0759 759 pair_query0759.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0759 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0864 pair0759 14 31 12 33 0 0 0 0 0 pair_query0864.permutations pair_query0759.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0864 pair0759 864 759 224 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0759 holo_map224 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    12 33 31 136 1 13 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0556 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 33 12 31 104 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0971 ordered_query0835 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 12 33 14 104 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2089 ordered_query2225 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 33 12 14 136 1 26 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2110 ordered_query0818
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1043 (by decide +kernel) )) scalar065_10)

theorem coefficient_0864_0812 :
    rowColumnCheck integerGrams directData pair0864 812 = true :=
  row_decoded_column integerGrams directData pair0864 pair0812 812 pair_query0812.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0812 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0864
    pair0812 14 31 13 32 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0864.permutations pair_query0812.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0864 pair0812 864 812 224 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0812
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 32 31 128 1 23 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0951 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0946 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    32 13 31 96 2 3 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0970 ordered_query0902 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 13 32 14 96 2 11 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2090 ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0320 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 32 13 14 128 1 36 33 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2109 ordered_query0885 mixed_map128 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1473 (by decide +kernel) )) scalar036_01)

theorem coefficient_0864_0864 :
    rowColumnCheck integerGrams directData pair0864 864 = true :=
  row_decoded_column integerGrams directData pair0864 pair0864 864 pair_query0864.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0864 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0864
    pair0864 14 31 14 31 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0864.permutations pair_query0864.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0864 pair0864 864 864 224 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0864 holo_map224
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 31 31 0 0 14 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0952 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0969 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 31
    14 31 224 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0969 ordered_query0969 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 14 31 14 224 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2091
    ordered_query2091 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 14 14 0 0 31 14 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2108 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2091 (by decide +kernel) )) scalar056_13)

theorem coefficient_0864_0915 :
    rowColumnCheck integerGrams directData pair0864 915 = true :=
  row_decoded_column integerGrams directData pair0864 pair0915 915 pair_query0915.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair0915 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0864 pair0915 14 31 15 30 0 0 0 0 0 pair_query0864.permutations pair_query0915.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0864 pair0915 864 915 224 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0864 pair_query0915 holo_map224 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    15 30 31 8 1 23 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0953 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0926 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 30 15 31 232 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0968 ordered_query1036 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 15 30 14 232 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2092 ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 15 14 8 1 16 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107 ordered_query1019 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_0864_1112 :
    rowColumnCheck integerGrams directData pair0864 1112 = true :=
  row_decoded_column integerGrams directData pair0864 pair1112 1112 pair_query1112.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair1112 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0864
    pair1112 14 31 19 29 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0864.permutations pair_query1112.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0864 pair1112 864 1112 224 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0864 pair_query1112
    holo_map224 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 19 29 31 74 3 3 15 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0957 ordered_query1974 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    29 19 31 170 2 4 23 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0967 ordered_query1304 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 19 29 14 170 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2096
    ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 29 19 14 74 3 16 10 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2106 ordered_query1287 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0864_1247 :
    rowColumnCheck integerGrams directData pair0864 1247 = true :=
  row_decoded_column integerGrams directData pair0864 pair1247 1247 pair_query1247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0864 pair1247 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0864 pair1247 14 31 22 26 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0864.permutations
    pair_query1247.permutations (row_hnum_of_cached_queries integerGrams directData pair0864 pair1247 864 1247 224 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0864
    pair_query1247 holo_map224 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 26 31 138 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0960 ordered_query1773 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    26 22 31 106 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0964 ordered_query1505 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 22 26 14 106 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2099
    ordered_query1756 mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 26 22 14 138 2 26 13 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2103 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0865_0036 :
    rowColumnCheck integerGrams directData pair0865 36 = true :=
  row_decoded_column integerGrams directData pair0865 pair0036 36 pair_query0036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0036 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0865 pair0036 14 32 0 36 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0865.permutations
    pair_query0036.permutations (row_hnum_of_cached_queries integerGrams directData pair0865 pair0036 865 36 96 2 3 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0865
    pair_query0036 holo_map096 holo_dim2 holo_nums2 entry_holo2_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 36 32 200 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0938 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    36 0 32 168 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0974 ordered_query0032 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 0 36 14 168 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2144 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 32 36 0 14 200 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2180 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) )) scalar063_04)

theorem coefficient_0865_0293 :
    rowColumnCheck integerGrams directData pair0865 293 = true :=
  row_decoded_column integerGrams directData pair0865 pair0293 293 pair_query0293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0293 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0865 pair0293 14 32 4 35 0 0 0 0 0 pair_query0865.permutations pair_query0293.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0865 pair0293 865 293 96 2 3 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0865 pair_query0293 holo_map096 holo_dim2 holo_nums2 entry_holo2_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4
    35 32 204 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0942 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 35 4 32 172 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0973 ordered_query0300 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 4 35 14 172 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2148 ordered_query2359 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 4 14 204 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2179 ordered_query0282 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0865_0534 :
    rowColumnCheck integerGrams directData pair0865 534 = true :=
  row_decoded_column integerGrams directData pair0865 pair0534 534 pair_query0534.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0534 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0865 pair0534 14 32 8 34 0 0 0 0 0 pair_query0865.permutations pair_query0534.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0865 pair0534 865 534 96 2 3 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0865 pair_query0534 holo_map096 holo_dim2 holo_nums2 entry_holo2_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8
    34 32 140 2 25 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 34 8 32 236 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0972 ordered_query0568 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 8 34 14 236 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2152 ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 8 14 140 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2178 ordered_query0550 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )) scalar065_10)

theorem coefficient_0865_0756 :
    rowColumnCheck integerGrams directData pair0865 756 = true :=
  row_decoded_column integerGrams directData pair0865 pair0756 756 pair_query0756.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0756 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0865 pair0756 14 32 12 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0865.permutations
    pair_query0756.permutations (row_hnum_of_cached_queries integerGrams directData pair0865 pair0756 865 756 96 2 3 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0865
    pair_query0756 holo_map096 holo_dim2 holo_nums2 entry_holo2_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12 30 32 136 1 13 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0950 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0526 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    30 12 32 232 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0968 ordered_query0836 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 12 30 14 232 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2156
    ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 12 14 136 1 16 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2174 ordered_query0818 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0643
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0865_0811 :
    rowColumnCheck integerGrams directData pair0865 811 = true :=
  row_decoded_column integerGrams directData pair0865 pair0811 811 pair_query0811.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0811 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0865 pair0811 14 32 13 31 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0865.permutations
    pair_query0811.permutations (row_hnum_of_cached_queries integerGrams directData pair0865 pair0811 865 811 96 2 3 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0865
    pair_query0811 holo_map096 holo_dim2 holo_nums2 entry_holo2_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13 31 32 128 1 23 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0951 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0956 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 31 13 32 224 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0969 ordered_query0903 mixed_map224
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 13 31 14 224 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2157 ordered_query2091 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 31 13 14 128 1 26 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2175 ordered_query0885 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1073 (by decide +kernel) )) scalar063_00)

theorem coefficient_0865_0865 :
    rowColumnCheck integerGrams directData pair0865 865 = true :=
  row_decoded_column integerGrams directData pair0865 pair0865 865 pair_query0865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0865 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0865
    pair0865 14 32 14 32 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0865.permutations pair_query0865.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0865 pair0865 865 865 96 2 3 3 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0865 pair_query0865 holo_map096 holo_dim2
    holo_nums2 entry_holo2_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 32 32 0 0 14 32 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0970 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 32 14 32 96 2 3 3 28
    1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0970 ordered_query0970 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 14 32 14 96 2 12 12 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2158
    ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0348 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 14 14 0 0 32 14 67
    1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2176 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2158 (by decide +kernel) )) scalar063_06)

theorem coefficient_0865_0918 :
    rowColumnCheck integerGrams directData pair0865 918 = true :=
  row_decoded_column integerGrams directData pair0865 pair0918 918 pair_query0918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0918 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0865 pair0918 14 32 15 33 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0865.permutations
    pair_query0918.permutations (row_hnum_of_cached_queries integerGrams directData pair0865 pair0918 865 918 96 2 3 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0865
    pair_query0918 holo_map096 holo_dim2 holo_nums2 entry_holo2_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 33 32 8 1 23 36 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0953 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0956 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    33 15 32 104 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0971 ordered_query1037 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 15 33 14 104 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2159
    ordered_query2225 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 15 14 8 1 26 33 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2177 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1073
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0865_0965 :
    rowColumnCheck integerGrams directData pair0865 965 = true :=
  row_decoded_column integerGrams directData pair0865 pair0965 965 pair_query0965.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair0965 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0865 pair0965 14 32 16 29 0 0 0 0 0 pair_query0865.permutations pair_query0965.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0865 pair0965 865 965 96 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0865 pair_query0965 holo_map096 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    16 29 32 202 3 2 15 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0954 ordered_query1975 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 29 16 32 170 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0967 ordered_query1104 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 16 29 14 170 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2160 ordered_query1957 mixed_map170
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 29 16 14 202 3 16 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2173
    ordered_query1086 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) )) scalar065_10)

theorem coefficient_0865_1158 :
    rowColumnCheck integerGrams directData pair0865 1158 = true :=
  row_decoded_column integerGrams directData pair0865 pair1158 1158 pair_query1158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair1158 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0865 pair1158 14 32 20 28 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0865.permutations
    pair_query1158.permutations (row_hnum_of_cached_queries integerGrams directData pair0865 pair1158 865 1158 96 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0865
    pair_query1158 holo_map096 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 20 28 32 206 3 6 15 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0958 ordered_query1908 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    28 20 32 174 3 6 15 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0966 ordered_query1372 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 20 28 14 174 3 16 12 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2164
    ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 28 20 14 206 3 16 12 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2172 ordered_query1354 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0865_1203 :
    rowColumnCheck integerGrams directData pair0865 1203 = true :=
  row_decoded_column integerGrams directData pair0865 pair1203 1203 pair_query1203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair1203 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0865
    pair1203 14 32 21 27 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0865.permutations pair_query1203.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0865 pair1203 865 1203 96 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0865 pair_query1203 holo_map096 holo_dim2
    holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 21 27 32 142 3 6 15 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0959
    ordered_query1841 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 27 21 32 238 3 6 15 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0965 ordered_query1439 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 21 27 14 238 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2165 ordered_query1823
    mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 27 21 14 142 3 16 12 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2171 ordered_query1421 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) )) scalar063_01)

theorem coefficient_0865_1244 :
    rowColumnCheck integerGrams directData pair0865 1244 = true :=
  row_decoded_column integerGrams directData pair0865 pair1244 1244 pair_query1244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair1244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0865 pair1244 14 32 22 23 0 0 0 0 0 pair_query0865.permutations pair_query1244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0865 pair1244 865 1244 96 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0865 pair_query1244 holo_map096 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    22 23 32 138 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0960 ordered_query1573 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 23 22 32 234 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0961 ordered_query1506 mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 22 23 14 234 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2166 ordered_query1555 mixed_map234 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 23 22 14 138 2 25 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2167 ordered_query1488 mixed_map138
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )) scalar065_10)

theorem coefficient_0865_1981 :
    rowColumnCheck integerGrams directData pair0865 1981 = true :=
  row_decoded_column integerGrams directData pair0865 pair1981 1981 pair_query1981.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair1981 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0865 pair1981 14 32 43 46 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0865.permutations
    pair_query1981.permutations (row_hnum_of_cached_queries integerGrams directData pair0865 pair1981 865 1981 96 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0865
    pair_query1981 holo_map096 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 43 46 32 137 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0981 ordered_query3114 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    46 43 32 233 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0984 ordered_query2913 mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 43 46 14 233 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2187
    ordered_query3096 mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 46 43 14 137 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2190 ordered_query2895 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0865_2176 :
    rowColumnCheck integerGrams directData pair0865 2176 = true :=
  row_decoded_column integerGrams directData pair0865 pair2176 2176 pair_query2176.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair2176 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0865 pair2176 14 32 53 56 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0865.permutations
    pair_query2176.permutations (row_hnum_of_cached_queries integerGrams directData pair0865 pair2176 865 2176 96 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0865
    pair_query2176 holo_map096 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 53 56 32 153 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0991 ordered_query3784 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    56 53 32 249 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0994 ordered_query3583 mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 53 56 14 249 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2197
    ordered_query3766 mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 56 53 14 153 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2200 ordered_query3565 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0865_2271 :
    rowColumnCheck integerGrams directData pair0865 2271 = true :=
  row_decoded_column integerGrams directData pair0865 pair2271 2271 pair_query2271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0865 pair2271 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0865 pair2271 14 32 63 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0865.permutations
    pair_query2271.permutations (row_hnum_of_cached_queries integerGrams directData pair0865 pair2271 865 2271 96 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0865
    pair_query2271 holo_map096 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 63 66 32 152 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1001 ordered_query4454 First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 66 63 32 248 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1004 ordered_query4253 First066Data.first066_mixed_map248
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 63 66 14 248 4 1 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2207 ordered_query4436 First066Data.first066_mixed_map248 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 32 66 63 14 152 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2210 ordered_query4235
    First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_0866_0102 :
    rowColumnCheck integerGrams directData pair0866 102 = true :=
  row_decoded_column integerGrams directData pair0866 pair0102 102 pair_query0102.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0866 pair0102 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0866 pair0102 14 33 1 36 0 0 0 0 0 pair_query0866.permutations pair_query0102.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0866 pair0102 866 102 104 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0866 pair_query0102 holo_map104 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1 36
    33 192 2 18 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query2445 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 36 1 33 168 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0974 ordered_query0100 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 1 36 14 168 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2212 ordered_query2426
    First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 36 1 14 192 2 4 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2247 ordered_query0081 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0121 (by decide +kernel) )) scalar065_10)

theorem coefficient_0866_0355 :
    rowColumnCheck integerGrams directData pair0866 355 = true :=
  row_decoded_column integerGrams directData pair0866 pair0355 355 pair_query0355.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0866 pair0355 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0866
    pair0355 14 33 5 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0866.permutations pair_query0355.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0866 pair0355 866 355 104 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0866 pair_query0355 holo_map104
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 35 33 196 2 26 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0943 ordered_query2378 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 35 5 33 172 3 6 3 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0973 ordered_query0368 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 5 35 14 172 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2216 ordered_query2359
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 35 5 14 196 2 4 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2246 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) )) scalar056_06)

theorem coefficient_0866_0592 :
    rowColumnCheck integerGrams directData pair0866 592 = true :=
  row_decoded_column integerGrams directData pair0866 pair0592 592 pair_query0592.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0866 pair0592 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0866 pair0592 14 33 9 34 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0866.permutations
    pair_query0592.permutations (row_hnum_of_cached_queries integerGrams directData pair0866 pair0592 866 592 104 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0866
    pair_query0592 holo_map104 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 34 33 132 2 26 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0947 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    34 9 33 236 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0972 ordered_query0636 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 9 34 14 236 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2220 ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33
    34 9 14 132 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2245 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0135 (by decide +kernel) )) scalar056_02)

theorem coefficient_0866_0757 :
    rowColumnCheck integerGrams directData pair0866 757 = true :=
  row_decoded_column integerGrams directData pair0866 pair0757 757 pair_query0757.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0866 pair0757 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0866 pair0757 14 33 12 31 0 0 0 0 0 pair_query0866.permutations pair_query0757.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0866 pair0757 866 757 104 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0866 pair_query0757 holo_map104 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 12
    31 33 136 1 13 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0950 ordered_query2110 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0546 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 31 12 33 224 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0969 ordered_query0837 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 12 31 14 224 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2223 ordered_query2091 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 31 12 14 136 1 36 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2242 ordered_query0818
    mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1443 (by decide +kernel) )) scalar065_10)

theorem coefficient_0866_0810 :
    rowColumnCheck integerGrams directData pair0866 810 = true :=
  row_decoded_column integerGrams directData pair0866 pair0810 810 pair_query0810.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0866 pair0810 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0866 pair0810 14 33 13 30 0 0 0 0 0 pair_query0866.permutations pair_query0810.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0866 pair0810 866 810 104 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0866 pair_query0810 holo_map104 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 13
    30 33 128 1 23 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0951 ordered_query2043 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0926 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 30 13 33 232 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0968 ordered_query0904 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 13 30 14 232 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2224 ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 30 13 14 128 1 16 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2241 ordered_query0885
    mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0673 (by decide +kernel) )) scalar065_10)

theorem coefficient_0866_0866 :
    rowColumnCheck integerGrams directData pair0866 866 = true :=
  row_decoded_column integerGrams directData pair0866 pair0866 866 pair_query0866.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0866 pair0866 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0866
    pair0866 14 33 14 33 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0866.permutations pair_query0866.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0866 pair0866 866 866 104 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0866 pair_query0866 holo_map104 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 33 33 0 0 14 33 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query2244 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0971 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 33 14 33 104 3 3 3 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0971 ordered_query0971 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 14 33 14 104 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2225 ordered_query2225
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 33 14 14 0 0 33 14 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2244 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2225 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0866_0917 :
    rowColumnCheck integerGrams directData pair0866 917 = true :=
  row_decoded_column integerGrams directData pair0866 pair0917 917 pair_query0917.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0866 pair0917 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0866
    pair0917 14 33 15 32 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0866.permutations pair_query0917.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0866 pair0917 866 917 104 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0866 pair_query0917 holo_map104
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 15 32 33 8 1 23 26 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0953 ordered_query2177 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0946 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 32 15 33 96 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0970 ordered_query1038 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 15 32 14 96 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2226
    ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 32 15 14 8 1 36 33 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2243 ordered_query1019 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1473
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0866_1015 :
    rowColumnCheck integerGrams directData pair0866 1015 = true :=
  row_decoded_column integerGrams directData pair0866 pair1015 1015 pair_query1015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0866 pair1015 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0866 pair1015 14 33 17 29 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0866.permutations
    pair_query1015.permutations (row_hnum_of_cached_queries integerGrams directData pair0866 pair1015 866 1015 104 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0866
    pair_query1015 holo_map104 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 17 29 33 194 3 3 15 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0955 ordered_query1976 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    29 17 33 170 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0967 ordered_query1172 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 17 29 14 170 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2228
    ordered_query1957 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 29 17 14 194 3 16 10 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2240 ordered_query1153 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0866_1245 :
    rowColumnCheck integerGrams directData pair0866 1245 = true :=
  row_decoded_column integerGrams directData pair0866 pair1245 1245 pair_query1245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0866 pair1245 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0866
    pair1245 14 33 22 24 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0866.permutations pair_query1245.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0866 pair1245 866 1245 104 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0866 pair_query1245 holo_map104
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 22 24 33 138 2 4 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0960 ordered_query1641 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 24 22 33 226 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0962 ordered_query1507 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0069
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 22 24 14 226 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2233 ordered_query1622
    mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 24 22 14 138 2 27 13 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2235 ordered_query1488 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0867_0166 :
    rowColumnCheck integerGrams directData pair0867 166 = true :=
  row_decoded_column integerGrams directData pair0867 pair0166 166 pair_query0166.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0867 pair0166 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0867 pair0166 14 34 2 35 0 0 0 0 0 pair_query0867.permutations pair_query0166.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0867 pair0166 867 166 236 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0867 pair_query0166 holo_map236 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2
    35 34 64 1 12 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query2379 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0506 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 35 2 34 172 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0973 ordered_query0168 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 2 35 14 172 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2280 ordered_query2359 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 35 2 14 64 1 36 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2313 ordered_query0148 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1442 (by decide +kernel) )) scalar065_10)

theorem coefficient_0867_0417 :
    rowColumnCheck integerGrams directData pair0867 417 = true :=
  row_decoded_column integerGrams directData pair0867 pair0417 417 pair_query0417.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0867 pair0417 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0867
    pair0417 14 34 6 36 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0867.permutations pair_query0417.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0867 pair0417 867 417 236 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0867 pair_query0417
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 36 34 68 1 32 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0944 ordered_query2446 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    36 6 34 168 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0974 ordered_query0436 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 6 36 14 168 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2284 ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 36 6 14 68 1 26 22 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2314 ordered_query0416 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1062 (by decide +kernel) )) scalar036_01)

theorem coefficient_0867_0532 :
    rowColumnCheck integerGrams directData pair0867 532 = true :=
  row_decoded_column integerGrams directData pair0867 pair0532 532 pair_query0532.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0867 pair0532 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0867 pair0532 14 34 8 32 0 0 0 0 0 pair_query0867.permutations pair_query0532.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0867 pair0532 867 532 236 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0867 pair_query0532 holo_map236 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 8
    32 34 140 2 25 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0946 ordered_query2178 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 32 8 34 96 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0970 ordered_query0570 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 8 32 14 96 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2286 ordered_query2158
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 32 8 14 140 2 13 20 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2310 ordered_query0550 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_0867_0591 :
    rowColumnCheck integerGrams directData pair0867 591 = true :=
  row_decoded_column integerGrams directData pair0867 pair0591 591 pair_query0591.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0867 pair0591 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0867 pair0591 14 34 9 33 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0867.permutations
    pair_query0591.permutations (row_hnum_of_cached_queries integerGrams directData pair0867 pair0591 867 591 236 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0867
    pair_query0591 holo_map236 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 9 33 34 132 2 26 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0947 ordered_query2245 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    33 9 34 104 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0971 ordered_query0637 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 9 33 14 104 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2287
    ordered_query2225 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 33 9 14 132 2 13 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2311 ordered_query0617 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0867_0645 :
    rowColumnCheck integerGrams directData pair0867 645 = true :=
  row_decoded_column integerGrams directData pair0867 pair0645 645 pair_query0645.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0867 pair0645 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0867 pair0645 14 34 10 30 0 0 0 0 0 pair_query0867.permutations pair_query0645.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0867 pair0645 867 645 236 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0867 pair_query0645 holo_map236 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    10 30 34 4 1 32 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0948 ordered_query2044 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1286 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 30 10 34 232 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0968 ordered_query0704 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 10 30 14 232 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2288 ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 30 10 14 4 1 16 22 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2308 ordered_query0684 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0867_0702 :
    rowColumnCheck integerGrams directData pair0867 702 = true :=
  row_decoded_column integerGrams directData pair0867 pair0702 702 pair_query0702.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0867 pair0702 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0867
    pair0702 14 34 11 31 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0867.permutations pair_query0702.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0867 pair0702 867 702 236 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0867 pair_query0702
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 11 31 34 12 2 26 4 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0949 ordered_query2111 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 31 11 34 224 3 3 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0969 ordered_query0771 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0059
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 11 31 14 224 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2289 ordered_query2091
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 31 11 14 12 2 13 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2309 ordered_query0751 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387 (by decide +kernel) )) scalar056_06)

theorem coefficient_0867_0867 :
    rowColumnCheck integerGrams directData pair0867 867 = true :=
  row_decoded_column integerGrams directData pair0867 pair0867 867 pair_query0867.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0867 pair0867 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0867
    pair0867 14 34 14 34 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0867.permutations pair_query0867.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0867 pair0867 867 867 236 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0867 pair_query0867 holo_map236
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 34 34 0 0 14 34 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0952 ordered_query2312 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0972 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 34
    14 34 236 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0972 ordered_query0972 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 14 34 14 236 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2292
    ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 34 14 14 0 0 34 14 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2312 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2292 (by decide +kernel) )) scalar056_13)

theorem coefficient_0867_1063 :
    rowColumnCheck integerGrams directData pair0867 1063 = true :=
  row_decoded_column integerGrams directData pair0867 pair1063 1063 pair_query1063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0867 pair1063 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0867
    pair1063 14 34 18 28 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0867.permutations pair_query1063.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0867 pair1063 867 1063 236 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0867 pair_query1063
    holo_map236 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 18 28 34 66 2 3 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0956 ordered_query1910 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    28 18 34 174 3 6 14 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0966 ordered_query1240 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 18 28 14 174 3 17 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2296
    ordered_query1890 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 28 18 14 66 2 27 12 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2306 ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0867_1201 :
    rowColumnCheck integerGrams directData pair0867 1201 = true :=
  row_decoded_column integerGrams directData pair0867 pair1201 1201 pair_query1201.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0867 pair1201 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0867 pair1201 14 34 21 25 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0867.permutations
    pair_query1201.permutations (row_hnum_of_cached_queries integerGrams directData pair0867 pair1201 867 1201 236 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0867
    pair_query1201 holo_map236 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 21 25 34 142 3 6 14 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0959 ordered_query1709 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    25 21 34 98 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0963 ordered_query1441 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 21 25 14 98 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2299
    ordered_query1689 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 25 21 14 142 3 17 12 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2303 ordered_query1421 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0868_0165 :
    rowColumnCheck integerGrams directData pair0868 165 = true :=
  row_decoded_column integerGrams directData pair0868 pair0165 165 pair_query0165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0868 pair0165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0868 pair0165 14 35 2 34 0 0 0 0 0 pair_query0868.permutations pair_query0165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0868 pair0165 868 165 172 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0868 pair_query0165 holo_map172 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 34
    35 64 1 12 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0940 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0516 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 34 2 35 236 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0972 ordered_query0169 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 2 34 14 236 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2347 ordered_query2292 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 2 14 64 1 26 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2379 ordered_query0148 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1042 (by decide +kernel) )) scalar065_10)

theorem coefficient_0868_0290 :
    rowColumnCheck integerGrams directData pair0868 290 = true :=
  row_decoded_column integerGrams directData pair0868 pair0290 290 pair_query0290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0868 pair0290 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0868 pair0290 14 35 4 32 0 0 0 0 0 pair_query0868.permutations pair_query0290.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0868 pair0290 868 290 172 3 6 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0868 pair_query0290 holo_map172 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 4 32
    35 204 2 25 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0942 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0704 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 32 4 35 96 2 3 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0970 ordered_query0303 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 32 14 96 2 18 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2349 ordered_query2158
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 4 14 204 2 13 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2377 ordered_query0282 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_0868_0353 :
    rowColumnCheck integerGrams directData pair0868 353 = true :=
  row_decoded_column integerGrams directData pair0868 pair0353 353 pair_query0353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0868 pair0353 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0868
    pair0353 14 35 5 33 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0868.permutations pair_query0353.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0868 pair0353 868 353 172 3 6 3 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0868 pair_query0353 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 5 33 35 196 2 26 4 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0943 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 33 5 35 104 3 3 6 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0971 ordered_query0370 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0060
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 5 33 14 104 3 12 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2350 ordered_query2225
    mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 5 14 196 2 13 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2378 ordered_query0349 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0387 (by decide +kernel) )) scalar056_06)

theorem coefficient_0868_0411 :
    rowColumnCheck integerGrams directData pair0868 411 = true :=
  row_decoded_column integerGrams directData pair0868 pair0411 411 pair_query0411.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0868 pair0411 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0868 pair0411 14 35 6 30 0 0 0 0 0 pair_query0868.permutations pair_query0411.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0868 pair0411 868 411 172 3 6 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0868 pair_query0411 holo_map172 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 6 30
    35 68 1 32 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0944 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1286 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 14 30 6 35 232 3 2 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0968 ordered_query0437 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0042
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 6 30 14 232 3 12 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2351 ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 6 14 68 1 16 22 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2375 ordered_query0416 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0662 (by decide +kernel) )) scalar065_10)

theorem coefficient_0868_0472 :
    rowColumnCheck integerGrams directData pair0868 472 = true :=
  row_decoded_column integerGrams directData pair0868 pair0472 472 pair_query0472.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0868 pair0472 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0868 pair0472 14 35 7 31 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0868.permutations
    pair_query0472.permutations (row_hnum_of_cached_queries integerGrams directData pair0868 pair0472 868 472 172 3 6 4 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0868
    pair_query0472 holo_map172 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 7 31 35 76 2 26 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0945 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0732 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    31 7 35 224 3 3 6 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0969 ordered_query0504 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 7 31 14 224 3 12 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2352 ordered_query2091 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    31 7 14 76 2 13 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2376 ordered_query0483 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0387 (by decide +kernel) )) scalar056_02)

theorem coefficient_0868_0651 :
    rowColumnCheck integerGrams directData pair0868 651 = true :=
  row_decoded_column integerGrams directData pair0868 pair0651 651 pair_query0651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0868 pair0651 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0868
    pair0651 14 35 10 36 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0868.permutations pair_query0651.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0868 pair0651 868 651 172 3 6 5 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0868 pair_query0651 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 10 36 35 4 1 32 36 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0948 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 36 10 35 168 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0974 ordered_query0705 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 10 36 14 168 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2355
    ordered_query2426 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 10 14 4 1 26 22 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2381 ordered_query0684 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1062
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0868_0868 :
    rowColumnCheck integerGrams directData pair0868 868 = true :=
  row_decoded_column integerGrams directData pair0868 pair0868 868 pair_query0868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0868 pair0868 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0868
    pair0868 14 35 14 35 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0868.permutations pair_query0868.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0868 pair0868 868 868 172 3 6 6 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0868 pair_query0868 holo_map172 holo_dim3
    holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 14 35 35 0 0 14 35 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0952
    ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0973 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 35 14 35 172 3 6 6 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0973 ordered_query0973 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0114
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 14 35 14 172 3 12 12 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2359 ordered_query2359
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 14 14 0 0 35 14 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2380 ordered_query0952 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2359 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0868_1062 :
    rowColumnCheck integerGrams directData pair0868 1062 = true :=
  row_decoded_column integerGrams directData pair0868 pair1062 1062 pair_query1062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0868 pair1062 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0868 pair1062 14 35 18 27 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0868.permutations
    pair_query1062.permutations (row_hnum_of_cached_queries integerGrams directData pair0868 pair1062 868 1062 172 3 6 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0868
    pair_query1062 holo_map172 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 18 27 35 66 2 3 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0956 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    27 18 35 238 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0965 ordered_query1241 mixed_map238 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 18 27 14 238 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2363 ordered_query1823 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    27 18 14 66 2 26 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2372 ordered_query1220 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0740 (by decide +kernel) )) scalar056_02)

theorem coefficient_0868_1155 :
    rowColumnCheck integerGrams directData pair0868 1155 = true :=
  row_decoded_column integerGrams directData pair0868 pair1155 1155 pair_query1155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0868 pair1155 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0868
    pair1155 14 35 20 25 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0868.permutations pair_query1155.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0868 pair1155 868 1155 172 3 6 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0868 pair_query1155 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 20 25 35 206 3 6 14 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0958 ordered_query1710 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 25 20 35 98 2 3 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0963 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0107
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 25 14 98 2 26 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2365 ordered_query1689 mixed_map098
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0740 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 25 20 14 206 3 17 12 18 1 (-1) (-23290947369021169875057275970)
    23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2370 ordered_query1354 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) )) scalar056_05)

theorem coefficient_0869_0032 :
    rowColumnCheck integerGrams directData pair0869 32 = true :=
  row_decoded_column integerGrams directData pair0869 pair0032 32 pair_query0032.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair0032 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0869 pair0032 14 36 0 32 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0869.permutations
    pair_query0032.permutations (row_hnum_of_cached_queries integerGrams directData pair0869 pair0032 869 32 168 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0869
    pair_query0032 holo_map168 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 0 32 36 200 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0938 ordered_query2180 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    32 0 36 96 2 3 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0970 ordered_query0036 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 0 32 14 96 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2412 ordered_query2158 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 32 0 14 200 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2444 ordered_query0014 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) )) scalar063_04)

theorem coefficient_0869_0099 :
    rowColumnCheck integerGrams directData pair0869 99 = true :=
  row_decoded_column integerGrams directData pair0869 pair0099 99 pair_query0099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair0099 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0869 pair0099 14 36 1 33 0 0 0 0 0 pair_query0869.permutations pair_query0099.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0869 pair0099 869 99 168 2 4 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0869 pair_query0099 holo_map168 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 1
    33 36 192 2 18 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0939 ordered_query2247 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 14 33 1 36 104 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0971 ordered_query0103 mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 1 33 14 104 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2413 ordered_query2225 mixed_map104 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 33 1 14 192 2 13 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2445 ordered_query0081 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )) scalar065_10)

theorem coefficient_0869_0161 :
    rowColumnCheck integerGrams directData pair0869 161 = true :=
  row_decoded_column integerGrams directData pair0869 pair0161 161 pair_query0161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0869 pair0161 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0869 pair0161 14 36 2 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0869.permutations
    pair_query0161.permutations (row_hnum_of_cached_queries integerGrams directData pair0869 pair0161 869 161 168 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0869
    pair_query0161 holo_map168 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14 2 30 36 64 1 12 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0940 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0486 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 14
    30 2 36 232 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0968 ordered_query0170 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 2 30 14 232 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2414
    ordered_query2024 mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 2 14 64 1 16 2 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2442 ordered_query0148 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0642
    (by decide +kernel) )) scalar063_03)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
