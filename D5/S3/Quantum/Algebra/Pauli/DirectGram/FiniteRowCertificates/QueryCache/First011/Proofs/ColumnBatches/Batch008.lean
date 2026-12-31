/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/ColumnBatches/Batch008
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/ColumnBatches/Batch008.coefficient_0733_1147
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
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

theorem coefficient_0733_1147 :
    rowColumnCheck integerGrams directData pair0733 1147 = true :=
  row_decoded_column integerGrams directData pair0733 pair1147 1147 pair_query1147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0733 pair1147 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0733 pair1147 11 62 19 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0733.permutations
    pair_query1147.permutations (row_hnum_of_cached_queries integerGrams directData pair0733 pair1147 733 1147 144 2 3 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0733
    pair_query1147 holo_map144 holo_dim2 holo_nums2 entry_holo2_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 19 64 62 70 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0756 ordered_query4350 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    64 19 62 214 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0801 ordered_query1335 mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 19 64 11 214 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4173
    ordered_query4299 mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 64 19 11 70 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4218 ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0733_1456 :
    rowColumnCheck integerGrams directData pair0733 1456 = true :=
  row_decoded_column integerGrams directData pair0733 pair1456 1456 pair_query1456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0733 pair1456 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0733 pair1456 11 62 26 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0733.permutations
    pair_query1456.permutations (row_hnum_of_cached_queries integerGrams directData pair0733 pair1456 733 1456 144 2 3 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0733
    pair_query1456 holo_map144 holo_dim2 holo_nums2 entry_holo2_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 26 65 62 102 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0763 ordered_query4417 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    65 26 62 246 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0802 ordered_query1804 mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 26 65 11 246 4 4 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4180
    ordered_query4366 mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 65 26 11 102 2 7 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4219 ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0733_1716 :
    rowColumnCheck integerGrams directData pair0733 1716 = true :=
  row_decoded_column integerGrams directData pair0733 pair1716 1716 pair_query1716.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0733 pair1716 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0733 pair1716 11 62 33 66 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0733.permutations
    pair_query1716.permutations (row_hnum_of_cached_queries integerGrams directData pair0733 pair1716 733 1716 144 2 3 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0733
    pair_query1716 holo_map144 holo_dim2 holo_nums2 entry_holo2_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 33 66 62 100 2 4 16 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0770 ordered_query4484 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0128 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 66 33 62 244 4 0 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0803 ordered_query2273 First066Data.first066_mixed_map244
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 33 66 11 244 4 4 5 6 1 1 (-2028164915325061554390167280)
    (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query4187 ordered_query4433 First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0029 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 62 66 33 11 100 2 7 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query4220 ordered_query2222
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0209 (by decide +kernel) )) scalar063_05)

theorem coefficient_0733_1826 :
    rowColumnCheck integerGrams directData pair0733 1826 = true :=
  row_decoded_column integerGrams directData pair0733 pair1826 1826 pair_query1826.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0733 pair1826 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0733 pair1826 11 62 37 50 0 0 0 0 0 pair_query0733.permutations pair_query1826.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0733 pair1826 733 1826 144 2 3 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0733 pair_query1826 holo_map144 holo_dim2 holo_nums2 entry_holo2_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    11 37 50 62 197 3 2 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0774 ordered_query3412 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 50 37 62 85 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0787 ordered_query2541 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 37 50 11 85 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4191 ordered_query3361 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 50 37 11 197 3 17 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4204 ordered_query2490 mixed_map197
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) )) scalar065_10)

theorem coefficient_0733_1854 :
    rowColumnCheck integerGrams directData pair0733 1854 = true :=
  row_decoded_column integerGrams directData pair0733 pair1854 1854 pair_query1854.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0733 pair1854 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0733 pair1854 11 62 38 49 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0733.permutations
    pair_query1854.permutations (row_hnum_of_cached_queries integerGrams directData pair0733 pair1854 733 1854 144 2 3 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0733
    pair_query1854 holo_map144 holo_dim2 holo_nums2 entry_holo2_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 38 49 62 205 3 4 14 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0775 ordered_query3345 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    49 38 62 93 3 4 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0786 ordered_query2608 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 38 49 11 93 3 17 9 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4192
    ordered_query3294 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 49 38 11 205 3 17 9 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query4203 ordered_query2557 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315
    (by decide +kernel) )) scalar063_02)

theorem coefficient_0733_1881 :
    rowColumnCheck integerGrams directData pair0733 1881 = true :=
  row_decoded_column integerGrams directData pair0733 pair1881 1881 pair_query1881.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0733 pair1881 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0733
    pair1881 11 62 39 48 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0733.permutations pair_query1881.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0733 pair1881 733 1881 144 2 3 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0733 pair_query1881 holo_map144
    holo_dim2 holo_nums2 entry_holo2_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 39 48 62 77 3 4 14 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0776 ordered_query3278 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 48 39 62 221 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0785 ordered_query2675 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 39 48 11 221 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4193 ordered_query3227
    mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 48 39 11 77 3 17 9 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query4202 ordered_query2624 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) )) scalar063_01)

theorem coefficient_0733_1907 :
    rowColumnCheck integerGrams directData pair0733 1907 = true :=
  row_decoded_column integerGrams directData pair0733 pair1907 1907 pair_query1907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0733 pair1907 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0733 pair1907 11 62 40 47 0 0 0 0 0 pair_query0733.permutations pair_query1907.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0733 pair1907 733 1907 144 2 3 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0733 pair_query1907 holo_map144 holo_dim2 holo_nums2 entry_holo2_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    11 40 47 62 69 2 4 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0777 ordered_query3211 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 47 40 62 213 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0784 ordered_query2742 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 40 47 11 213 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4194 ordered_query3160 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 62 47 40 11 69 2 25 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4201 ordered_query2691 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) )) scalar065_10)

theorem coefficient_0734_0256 :
    rowColumnCheck integerGrams directData pair0734 256 = true :=
  row_decoded_column integerGrams directData pair0734 pair0256 256 pair_query0256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0734 pair0256 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0734 pair0256 11 63 3 61 0 0 0 0 0 pair_query0734.permutations pair_query0256.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0734 pair0256 734 256 148 3 5 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0734 pair_query0256 holo_map148 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 3 61
    63 68 1 13 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0740 ordered_query4150 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0549 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 61 3 63 208 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0798 ordered_query0264 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 3 61 11 208 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query4224 ordered_query4098 mixed_map208 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 61 3 11 68 1 39 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query4282 ordered_query0212 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1563 (by decide +kernel) )) scalar065_10)

theorem coefficient_0734_0318 :
    rowColumnCheck integerGrams directData pair0734 318 = true :=
  row_decoded_column integerGrams directData pair0734 pair0318 318 pair_query0318.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0734 pair0318 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0734 pair0318 11 63 4 60 0 0 0 0 0 pair_query0734.permutations pair_query0318.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0734 pair0318 734 318 148 3 5 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0734 pair_query0318 holo_map148 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 4 60
    63 192 2 21 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0741 ordered_query4083 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0595 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 11 60 4 63 84 2 4 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0797 ordered_query0331 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 4 60 11 84 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4225 ordered_query4031
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 60 4 11 192 2 16 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query4281 ordered_query0279 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0472 (by decide +kernel) )) scalar065_10)

theorem coefficient_0734_0379 :
    rowColumnCheck integerGrams directData pair0734 379 = true :=
  row_decoded_column integerGrams directData pair0734 pair0379 379 pair_query0379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0734 pair0379 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0734
    pair0379 11 63 5 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0734.permutations pair_query0379.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0734 pair0379 734 379 148 3 5 4 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0734 pair_query0379 holo_map148
    holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 5 59 63 200 2 23 7 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0742 ordered_query4016 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 59 5 63 92 3 4 5 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0796 ordered_query0398 mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0077
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 5 59 11 92 3 13 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4226 ordered_query3964
    mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 59 5 11 200 2 16 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4280 ordered_query0346 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0474 (by decide +kernel) )) scalar056_06)

theorem coefficient_0734_0439 :
    rowColumnCheck integerGrams directData pair0734 439 = true :=
  row_decoded_column integerGrams directData pair0734 pair0439 439 pair_query0439.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0734 pair0439 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0734 pair0439 11 63 6 58 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0734.permutations
    pair_query0439.permutations (row_hnum_of_cached_queries integerGrams directData pair0734 pair0439 734 439 148 3 5 3 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0734
    pair_query0439 holo_map148 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 6 58 63 72 2 23 7 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0743 ordered_query3949 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0651 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    58 6 63 220 3 4 5 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0795 ordered_query0465 mixed_map220 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 6 58 11 220 3 13 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4227 ordered_query3897 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63
    58 6 11 72 2 16 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4279 ordered_query0413 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0474 (by decide +kernel) )) scalar056_02)

theorem coefficient_0734_0498 :
    rowColumnCheck integerGrams directData pair0734 498 = true :=
  row_decoded_column integerGrams directData pair0734 pair0498 498 pair_query0498.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0734 pair0498 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0734 pair0498 11 63 7 57 0 0 0 0 0 pair_query0734.permutations pair_query0498.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0734 pair0498 734 498 148 3 5 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0734 pair_query0498 holo_map148 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 7 57
    63 64 1 23 9 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0744 ordered_query3882 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0929 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 11 57 7 63 212 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0794 ordered_query0532 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0041
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 7 57 11 212 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4228 ordered_query3830 mixed_map212 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 57 7 11 64 1 19 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query4278 ordered_query0480 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0793 (by decide +kernel) )) scalar065_10)

theorem coefficient_0734_0734 :
    rowColumnCheck integerGrams directData pair0734 734 = true :=
  row_decoded_column integerGrams directData pair0734 pair0734 734 pair_query0734.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0734 pair0734 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0734
    pair0734 11 63 11 63 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0734.permutations pair_query0734.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0734 pair0734 734 734 148 3 5 5 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0734 pair_query0734 holo_map148 holo_dim3
    holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 63 63 0 0 11 63 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query4284 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0800 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 63 11 63 148 3 5 5 18
    1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0800 ordered_query0800 mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0095
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 11 63 11 148 3 13 13 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query4232 ordered_query4232
    mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 63 11 11 0 0 63 11 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4284 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4232 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0734_0947 :
    rowColumnCheck integerGrams directData pair0734 947 = true :=
  row_decoded_column integerGrams directData pair0734 pair0947 947 pair_query0947.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0734 pair0947 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0734
    pair0947 11 63 15 62 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0734.permutations pair_query0947.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0734 pair0947 734 947 148 3 5 6 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0734 pair_query0947 holo_map148
    holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 15 62 63 4 1 23 29 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0752 ordered_query4217 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0949 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 62 15 63 144 2 3 4 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0799 ordered_query1068 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 15 62 11 144 2 13 12 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query4236
    ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0376 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 62 15 11 4 1 39 33 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4283 ordered_query1016 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1593
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0734_1911 :
    rowColumnCheck integerGrams directData pair0734 1911 = true :=
  row_decoded_column integerGrams directData pair0734 pair1911 1911 pair_query1911.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0734 pair1911 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0734
    pair1911 11 63 40 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0734.permutations pair_query1911.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0734 pair1911 734 1911 148 3 5 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0734 pair_query1911 holo_map148
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 40 51 63 69 2 4 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0777 ordered_query3480 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 51 40 63 209 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0788 ordered_query2743 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 40 51 11 209 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query4261 ordered_query3428
    mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 51 40 11 69 2 27 13 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4272 ordered_query2691 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) )) scalar056_06)

theorem coefficient_0734_1936 :
    rowColumnCheck integerGrams directData pair0734 1936 = true :=
  row_decoded_column integerGrams directData pair0734 pair1936 1936 pair_query1936.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0734 pair1936 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0734 pair1936 11 63 41 50 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0734.permutations
    pair_query1936.permutations (row_hnum_of_cached_queries integerGrams directData pair0734 pair1936 734 1936 148 3 5 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0734
    pair_query1936 holo_map148 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 41 50 63 193 3 5 14 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0778 ordered_query3413 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11
    50 41 63 85 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0787 ordered_query2810 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 41 50 11 85 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4262
    ordered_query3361 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 63 50 41 11 193 3 17 13 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query4271 ordered_query2758 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0735_0735 :
    rowColumnCheck integerGrams directData pair0735 735 = true :=
  row_decoded_column integerGrams directData pair0735 pair0735 735 pair_query0735.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0735 pair0735 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0735
    pair0735 11 64 11 64 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0735.permutations pair_query0735.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0735 pair0735 735 735 214 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0735 pair_query0735 holo_map214 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 64 64 0 0 11 64 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query4352 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0801 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 64 11 64 214 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0801 ordered_query0801 mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 11 64 11 214 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4299 ordered_query4299 mixed_map214
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 64 11 11 0 0 64 11 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4352 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4299 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0735_1145 :
    rowColumnCheck integerGrams directData pair0735 1145 = true :=
  row_decoded_column integerGrams directData pair0735 pair1145 1145 pair_query1145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0735 pair1145 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0735
    pair1145 11 64 19 62 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0735.permutations pair_query1145.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0735 pair1145 735 1145 214 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0735 pair_query1145 holo_map214
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 19 62 64 70 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0756 ordered_query4218 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 62 19 64 144 2 3 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0799 ordered_query1337 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 19 62 11 144 2 14 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4307
    ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0404 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 62 19 11 70 2 16 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4350 ordered_query1284 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0735_1236 :
    rowColumnCheck integerGrams directData pair0735 1236 = true :=
  row_decoded_column integerGrams directData pair0735 pair1236 1236 pair_query1236.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0735 pair1236 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0735
    pair1236 11 64 21 60 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0735.permutations pair_query1236.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0735 pair1236 735 1236 214 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0735 pair_query1236 holo_map214
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 21 60 64 130 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0758 ordered_query4084 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 60 21 64 84 2 4 5 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0797 ordered_query1471 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 21 60 11 84 2 14 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4309
    ordered_query4031 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 64 60 21 11 130 2 16 12
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4348 ordered_query1418 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0736_0736 :
    rowColumnCheck integerGrams directData pair0736 736 = true :=
  row_decoded_column integerGrams directData pair0736 pair0736 736 pair_query0736.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0736 pair0736 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0736
    pair0736 11 65 11 65 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0736.permutations pair_query0736.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0736 pair0736 736 736 246 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0736 pair_query0736 holo_map246 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 65 65 0 0 11 65 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query4420 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0802 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 65 11 65 246 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0802 ordered_query0802 mixed_map246 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0000
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 11 65 11 246 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4366 ordered_query4366 mixed_map246
    First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 65 11 11 0 0 65 11 67 1 1 13743890119765357551499506552
    13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4420 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4366 (by decide +kernel) ))
    scalar036_04)

theorem coefficient_0736_1453 :
    rowColumnCheck integerGrams directData pair0736 1453 = true :=
  row_decoded_column integerGrams directData pair0736 pair1453 1453 pair_query1453.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0736 pair1453 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0736
    pair1453 11 65 26 62 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0736.permutations pair_query1453.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0736 pair1453 736 1453 246 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0736 pair_query1453 holo_map246
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 26 62 65 102 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0763 ordered_query4219 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 62 26 65 144 2 3 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0799 ordered_query1807 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 26 62 11 144 2 15 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4381
    ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0432 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 62 26 11 102 2 16 13
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4417 ordered_query1753 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0736_1530 :
    rowColumnCheck integerGrams directData pair0736 1530 = true :=
  row_decoded_column integerGrams directData pair0736 pair1530 1530 pair_query1530.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0736 pair1530 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0736
    pair1530 11 65 28 60 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0736.permutations pair_query1530.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0736 pair1530 736 1530 246 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0736 pair_query1530 holo_map246
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 28 60 65 162 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0765 ordered_query4085 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 60 28 65 84 2 4 6 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0797 ordered_query1941 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 28 60 11 84 2 15 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4383
    ordered_query4031 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 65 60 28 11 162 2 16 12
    28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4415 ordered_query1887 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460
    (by decide +kernel) )) scalar036_00)

theorem coefficient_0737_0737 :
    rowColumnCheck integerGrams directData pair0737 737 = true :=
  row_decoded_column integerGrams directData pair0737 pair0737 737 pair_query0737.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0737 pair0737 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0737
    pair0737 11 66 11 66 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query0737.permutations pair_query0737.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0737 pair0737 737 737 244 4 0 0 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query0737 pair_query0737 holo_map244 holo_dim4
    holo_nums4 entry_holo4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 11 66 66 0 0 11 66 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query0748
    ordered_query4488 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0803 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 66 11 66 244 4 0 0 6
    1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query0803 ordered_query0803 First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0000 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 11 66 11 244 4 5 5 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4433
    ordered_query4433 First066Data.first066_mixed_map244 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 66 11 11 0 0 66 11 67
    1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4488 ordered_query0748 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4433 (by decide +kernel) )) scalar036_04)

theorem coefficient_0737_1712 :
    rowColumnCheck integerGrams directData pair0737 1712 = true :=
  row_decoded_column integerGrams directData pair0737 pair1712 1712 pair_query1712.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0737 pair1712 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0737
    pair1712 11 66 33 62 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0737.permutations pair_query1712.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0737 pair1712 737 1712 244 4 0 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0737 pair_query1712 holo_map244
    holo_dim4 holo_nums4 entry_holo4_0001 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 33 62 66 100 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0770 ordered_query4220 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 62
    33 66 144 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0799 ordered_query2277 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 33 62 11 144 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4455 ordered_query4165 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 62 33 11 100 2 16 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4484 ordered_query2222 First066Data.first066_mixed_map100
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461 (by decide +kernel) )) scalar036_00)

theorem coefficient_0737_1775 :
    rowColumnCheck integerGrams directData pair0737 1775 = true :=
  row_decoded_column integerGrams directData pair0737 pair1775 1775 pair_query1775.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0737 pair1775 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0737
    pair1775 11 66 35 60 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query0737.permutations pair_query1775.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0737 pair1775 737 1775 244 4 0 2 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query0737 pair_query1775 holo_map244
    holo_dim4 holo_nums4 entry_holo4_0002 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 35 60 66 160 2 3 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query0772 ordered_query4086 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 11 60
    35 66 84 2 4 7 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query0797 ordered_query2411 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0119 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 66 35 60 11 84 2 16 13 28 1 1 3909036296537834856024804030 3909036296537834856024804030
    IntegerQuarticData.mixed2 ordered_query4457 ordered_query4031 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0461 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 66 60 35 11 160 2 16 12 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4482 ordered_query2356 First066Data.first066_mixed_map160
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0460 (by decide +kernel) )) scalar036_00)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
