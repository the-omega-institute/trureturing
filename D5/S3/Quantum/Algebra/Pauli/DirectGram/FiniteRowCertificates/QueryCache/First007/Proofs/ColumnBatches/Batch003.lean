/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch003.coefficient_0460_1543
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0460_1543 :
    rowColumnCheck integerGrams directData pair0460 1543 = true :=
  row_decoded_column integerGrams directData pair0460 pair1543 1543 pair_query1543.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0460 pair1543 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0460
    pair1543 7 19 29 35 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0460.permutations pair_query1543.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0460 pair1543 460 1543 6 2 4 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0460 pair_query1543 holo_map006 holo_dim2
    holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 29 35 19 230 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0498 ordered_query2364 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 35 29 19 224 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0504 ordered_query1962 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0123
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 29 35 7 224 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1302 ordered_query2352
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 35 29 7 230 3 14 13 18 (-1) (-1)
    11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1308 ordered_query1950 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0460_1930 :
    rowColumnCheck integerGrams directData pair0460 1930 = true :=
  row_decoded_column integerGrams directData pair0460 pair1930 1930 pair_query1930.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0460 pair1930 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0460 pair1930 7 19 41 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0460.permutations
    pair_query1930.permutations (row_hnum_of_cached_queries integerGrams directData pair0460 pair1930 460 1930 6 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0460
    pair_query1930 holo_map006 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 41 44 19 129 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0510 ordered_query2967 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    44 41 19 135 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0513 ordered_query2766 mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 41 44 7 135 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1314
    ordered_query2955 mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 44 41 7 129 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1317 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0460_2145 :
    rowColumnCheck integerGrams directData pair0460 2145 = true :=
  row_decoded_column integerGrams directData pair0460 pair2145 2145 pair_query2145.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0460 pair2145 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0460 pair2145 7 19 51 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0460.permutations
    pair_query2145.permutations (row_hnum_of_cached_queries integerGrams directData pair0460 pair2145 460 2145 6 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0460
    pair_query2145 holo_map006 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51 54 19 145 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0520 ordered_query3637 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    54 51 19 151 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0523 ordered_query3436 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 51 54 7 151 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1324
    ordered_query3625 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 54 51 7 145 2 5 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1327 ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0151
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0460_2260 :
    rowColumnCheck integerGrams directData pair0460 2260 = true :=
  row_decoded_column integerGrams directData pair0460 pair2260 2260 pair_query2260.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0460 pair2260 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0460 pair2260 7 19 61 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0460.permutations
    pair_query2260.permutations (row_hnum_of_cached_queries integerGrams directData pair0460 pair2260 460 2260 6 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0460
    pair_query2260 holo_map006 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 61 64 19 144 2 2 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0530 ordered_query4307 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 64 61 19 150 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0533 ordered_query4106 mixed_map150 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19 61 64 7 150 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1334 ordered_query4295 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 19
    64 61 7 144 2 5 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1337 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0151 (by decide +kernel) )) scalar063_05)

theorem coefficient_0461_0019 :
    rowColumnCheck integerGrams directData pair0461 19 = true :=
  row_decoded_column integerGrams directData pair0461 pair0019 19 pair_query0019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair0019 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0461 pair0019 7 20 0 19 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0461.permutations
    pair_query0019.permutations (row_hnum_of_cached_queries integerGrams directData pair0461 pair0019 461 19 130 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0461
    pair_query0019 holo_map130 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 19 20 132 2 17 2 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0469 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0478 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    19 0 20 6 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0488 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 0 19 7 6 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1340
    ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 0 7 132 2 11 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1359 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0308
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0461_0084 :
    rowColumnCheck integerGrams directData pair0461 84 = true :=
  row_decoded_column integerGrams directData pair0461 pair0084 84 pair_query0084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair0084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0461 pair0084 7 20 1 18 0 0 0 0 0 pair_query0461.permutations pair_query0084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0461 pair0084 461 84 130 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0461 pair_query0084 holo_map130 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1
    18 20 140 2 19 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 18 1 20 14 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0487 ordered_query0087 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 1 18 7 14 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1341 ordered_query1213 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 1 7 140 2 11 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1358 ordered_query0074 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_0461_0148 :
    rowColumnCheck integerGrams directData pair0461 148 = true :=
  row_decoded_column integerGrams directData pair0461 pair0148 148 pair_query0148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair0148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0461 pair0148 7 20 2 17 0 0 0 0 0 pair_query0461.permutations pair_query0148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0461 pair0148 461 148 130 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0461 pair_query0148 holo_map130 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2
    17 20 12 2 19 2 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0534 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 17 2 20 142 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0486 ordered_query0154 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0072
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 2 17 7 142 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1342 ordered_query1146 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 2 7 12 2 11 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1357 ordered_query0141 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0316 (by decide +kernel) )) scalar065_10)

theorem coefficient_0461_0211 :
    rowColumnCheck integerGrams directData pair0461 211 = true :=
  row_decoded_column integerGrams directData pair0461 pair0211 211 pair_query0211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair0211 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0461 pair0211 7 20 3 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0461.permutations
    pair_query0211.permutations (row_hnum_of_cached_queries integerGrams directData pair0461 pair0211 461 211 130 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0461
    pair_query0211 holo_map130 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 16 20 4 1 13 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0472 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    16 3 20 134 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0485 ordered_query0221 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 3 16 7 134 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1343
    ordered_query1079 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 3 7 4 1 14 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1356 ordered_query0208 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0563
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0461_0461 :
    rowColumnCheck integerGrams directData pair0461 461 = true :=
  row_decoded_column integerGrams directData pair0461 pair0461 461 pair_query0461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair0461 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0461
    pair0461 7 20 7 20 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0461.permutations pair_query0461.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0461 pair0461 461 461 130 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0461 pair_query0461 holo_map130
    holo_dim2 holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 20 20 0 0 7 20 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 7
    20 130 2 2 2 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0489 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 20 7 130 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1347
    ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 7 7 0 0 20 7 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1360 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1347 (by decide +kernel) )) scalar063_06)

theorem coefficient_0461_0692 :
    rowColumnCheck integerGrams directData pair0461 692 = true :=
  row_decoded_column integerGrams directData pair0461 pair0692 692 pair_query0692.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair0692 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0461 pair0692 7 20 11 21 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0461.permutations
    pair_query0692.permutations (row_hnum_of_cached_queries integerGrams directData pair0461 pair0692 461 692 130 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0461
    pair_query0692 holo_map130 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 21 20 64 1 33 24 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0480 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1344 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 21 11 20 194 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0490 ordered_query0757 mixed_map194
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 11 21 7 194 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1351 ordered_query1414 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 21 11 7 64 1 34 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1361 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1383 (by decide +kernel) )) scalar063_00)

theorem coefficient_0461_0907 :
    rowColumnCheck integerGrams directData pair0461 907 = true :=
  row_decoded_column integerGrams directData pair0461 pair0907 907 pair_query0907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair0907 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0461 pair0907 7 20 15 22 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0461.permutations
    pair_query0907.permutations (row_hnum_of_cached_queries integerGrams directData pair0461 pair0907 461 907 130 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0461
    pair_query0907 holo_map130 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 22 20 68 1 23 34 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0484 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0954 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 22 15 20 198 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0491 ordered_query1025 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 15 22 7 198 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1355 ordered_query1481 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 22 15 7 68 1 24 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1362 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0993 (by decide +kernel) )) scalar063_00)

theorem coefficient_0461_1298 :
    rowColumnCheck integerGrams directData pair0461 1298 = true :=
  row_decoded_column integerGrams directData pair0461 pair1298 1298 pair_query1298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair1298 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0461 pair1298 7 20 23 33 0 0 0 0 0 pair_query0461.permutations pair_query1298.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0461 pair1298 461 1298 130 2 2 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0461 pair_query1298 holo_map130 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 23
    33 20 166 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0492 ordered_query2231 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 33 23 20 36 2 4 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0502 ordered_query1561 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0132 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 23 33 7 36 2 25 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query2218
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0713 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 33 23 7 166 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query1373 ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0461_1340 :
    rowColumnCheck integerGrams directData pair0461 1340 = true :=
  row_decoded_column integerGrams directData pair0461 pair1340 1340 pair_query1340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair1340 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0461 pair1340 7 20 24 32 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0461.permutations
    pair_query1340.permutations (row_hnum_of_cached_queries integerGrams directData pair0461 pair1340 461 1340 130 2 2 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0461
    pair_query1340 holo_map130 holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 24 32 20 174 3 4 16 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0493 ordered_query2164 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 32 24 20 44 3 4 14 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0501 ordered_query1628 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 24 32 7 44 3 17 9 18 (-1) 1 11852506673156797882089775920
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1364 ordered_query2151 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 32 24 7 174 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1372 ordered_query1615 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0461_1381 :
    rowColumnCheck integerGrams directData pair0461 1381 = true :=
  row_decoded_column integerGrams directData pair0461 pair1381 1381 pair_query1381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair1381 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0461
    pair1381 7 20 25 31 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0461.permutations pair_query1381.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0461 pair1381 461 1381 130 2 2 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0461 pair_query1381 holo_map130
    holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 25 31 20 46 3 4 16 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0494 ordered_query2097 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 31 25 20 172 3 4 14 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0500 ordered_query1695 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0086
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 25 31 7 172 3 17 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1365 ordered_query2084
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 31 25 7 46 3 15 9 18 (-1) 1 (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1371 ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_01)

theorem coefficient_0461_1421 :
    rowColumnCheck integerGrams directData pair0461 1421 = true :=
  row_decoded_column integerGrams directData pair0461 pair1421 1421 pair_query1421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair1421 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0461 pair1421 7 20 26 30 0 0 0 0 0 pair_query0461.permutations pair_query1421.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0461 pair1421 461 1421 130 2 2 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0461 pair_query1421 holo_map130 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 26
    30 20 38 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0495 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 30 26 20 164 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0499 ordered_query1762 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 26 30 7 164 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1366 ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 30 26 7 38 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query1749 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0461_1904 :
    rowColumnCheck integerGrams directData pair0461 1904 = true :=
  row_decoded_column integerGrams directData pair0461 pair1904 1904 pair_query1904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair1904 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0461 pair1904 7 20 40 44 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0461.permutations
    pair_query1904.permutations (row_hnum_of_cached_queries integerGrams directData pair0461 pair1904 461 1904 130 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0461
    pair_query1904 holo_map130 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 40 44 20 5 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0509 ordered_query2968 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    44 40 20 135 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0513 ordered_query2700 mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 40 44 7 135 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1380
    ordered_query2955 mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44 40 7 5 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1384 ordered_query2687 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0461_2129 :
    rowColumnCheck integerGrams directData pair0461 2129 = true :=
  row_decoded_column integerGrams directData pair0461 pair2129 2129 pair_query2129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair2129 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0461 pair2129 7 20 50 54 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0461.permutations
    pair_query2129.permutations (row_hnum_of_cached_queries integerGrams directData pair0461 pair2129 461 2129 130 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0461
    pair_query2129 holo_map130 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 50 54 20 21 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0519 ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    54 50 20 151 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0523 ordered_query3370 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 50 54 7 151 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1390
    ordered_query3625 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 54 50 7 21 2 5 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1394 ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0153
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0461_2254 :
    rowColumnCheck integerGrams directData pair0461 2254 = true :=
  row_decoded_column integerGrams directData pair0461 pair2254 2254 pair_query2254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0461 pair2254 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0461 pair2254 7 20 60 64 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0461.permutations
    pair_query2254.permutations (row_hnum_of_cached_queries integerGrams directData pair0461 pair2254 461 2254 130 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0461
    pair_query2254 holo_map130 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 60 64 20 20 2 4 14 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0529 ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0126 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 64 60 20 150 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0533 ordered_query4040 mixed_map150 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 60 64 7 150 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1400 ordered_query4295 mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    64 60 7 20 2 5 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1404 ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0153 (by decide +kernel) )) scalar063_05)

theorem coefficient_0462_0217 :
    rowColumnCheck integerGrams directData pair0462 217 = true :=
  row_decoded_column integerGrams directData pair0462 pair0217 217 pair_query0217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0462 pair0217 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0462 pair0217 7 21 3 22 0 0 0 0 0 pair_query0462.permutations pair_query0217.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0462 pair0217 462 217 194 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0462 pair_query0217 holo_map194 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3
    22 21 4 1 13 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0554 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 22 3 21 198 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0491 ordered_query0222 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 3 22 7 198 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1410 ordered_query1481 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 3 7 4 1 24 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1429 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0963 (by decide +kernel) )) scalar065_10)

theorem coefficient_0462_0462 :
    rowColumnCheck integerGrams directData pair0462 462 = true :=
  row_decoded_column integerGrams directData pair0462 pair0462 462 pair_query0462.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0462 pair0462 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0462
    pair0462 7 21 7 21 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0462.permutations pair_query0462.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0462 pair0462 462 462 194 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0462 pair_query0462 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 21 21 0 0 7 21 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 21 7
    21 194 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0490 ordered_query0490 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 7 21 7 194 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1414
    ordered_query1414 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 7 7 0 0 21 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1428 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1414 (by decide +kernel) )) scalar056_13)

theorem coefficient_0462_0691 :
    rowColumnCheck integerGrams directData pair0462 691 = true :=
  row_decoded_column integerGrams directData pair0462 pair0691 691 pair_query0691.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0462 pair0691 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0462
    pair0691 7 21 11 20 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0462.permutations pair_query0691.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0462 pair0691 462 691 194 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0462 pair_query0691
    holo_map194 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 20 21 64 1 33 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0480 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1354 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    20 11 21 130 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0489 ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 11 20 7 130 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1418
    ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 11 7 64 1 24 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1427 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0983
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0462_0745 :
    rowColumnCheck integerGrams directData pair0462 745 = true :=
  row_decoded_column integerGrams directData pair0462 pair0745 745 pair_query0745.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0462 pair0745 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0462 pair0745 7 21 12 19 0 0 0 0 0 pair_query0462.permutations pair_query0745.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0462 pair0745 462 745 194 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0462 pair_query0745 holo_map194 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12
    19 21 196 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0590 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 19 12 21 6 2 4 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0488 ordered_query0825 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 12 19 7 6 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1419 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 12 7 196 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1426 ordered_query0811
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) )) scalar065_10)

theorem coefficient_0462_0798 :
    rowColumnCheck integerGrams directData pair0462 798 = true :=
  row_decoded_column integerGrams directData pair0462 pair0798 798 pair_query0798.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0462 pair0798 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0462
    pair0798 7 21 13 18 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0462.permutations pair_query0798.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0462 pair0798 462 798 194 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0462 pair_query0798
    holo_map194 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 18 21 204 2 23 2 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0482 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 18 13 21 14 3 4 6 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0487 ordered_query0892 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 13 18 7 14 3 12 9 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1420 ordered_query1213 mixed_map014
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 13 7 204 2 11 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1425 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) )) scalar056_06)

theorem coefficient_0462_0850 :
    rowColumnCheck integerGrams directData pair0462 850 = true :=
  row_decoded_column integerGrams directData pair0462 pair0850 850 pair_query0850.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0462 pair0850 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0462 pair0850 7 21 14 17 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0462.permutations
    pair_query0850.permutations (row_hnum_of_cached_queries integerGrams directData pair0462 pair0850 462 850 194 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0462
    pair_query0850 holo_map194 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 17 21 76 2 23 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0483 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    17 14 21 142 3 4 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0486 ordered_query0959 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 14 17 7 142 3 12 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1421
    ordered_query1146 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 14 7 76 2 11 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1424 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0462_0901 :
    rowColumnCheck integerGrams directData pair0462 901 = true :=
  row_decoded_column integerGrams directData pair0462 pair0901 901 pair_query0901.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0462 pair0901 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0462 pair0901 7 21 15 16 0 0 0 0 0 pair_query0462.permutations pair_query0901.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0462 pair0901 462 901 194 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0462 pair_query0901 holo_map194 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15
    16 21 68 1 23 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0924 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 16 15 21 134 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0485 ordered_query1026 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 15 16 7 134 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1422 ordered_query1079 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 15 7 68 1 14 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1423 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0593 (by decide +kernel) )) scalar065_10)

theorem coefficient_0462_1427 :
    rowColumnCheck integerGrams directData pair0462 1427 = true :=
  row_decoded_column integerGrams directData pair0462 pair1427 1427 pair_query1427.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0462 pair1427 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0462
    pair1427 7 21 26 36 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0462.permutations pair_query1427.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0462 pair1427 462 1427 194 3 6 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0462 pair_query1427 holo_map194
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 26 36 21 38 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0495 ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 36 26 21 228 3 5 14 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0505 ordered_query1763 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0104
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 26 36 7 228 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1433 ordered_query2419
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 36 26 7 38 2 22 13 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1443 ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) )) scalar056_06)

theorem coefficient_0462_1541 :
    rowColumnCheck integerGrams directData pair0462 1541 = true :=
  row_decoded_column integerGrams directData pair0462 pair1541 1541 pair_query1541.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0462 pair1541 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0462 pair1541 7 21 29 33 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0462.permutations
    pair_query1541.permutations (row_hnum_of_cached_queries integerGrams directData pair0462 pair1541 462 1541 194 3 6 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0462
    pair_query1541 holo_map194 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 29 33 21 230 3 5 16 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0498 ordered_query2232 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 33 29 21 36 2 4 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0502 ordered_query1964
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 29 33 7 36 2 26 13 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1436 ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0741 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 33 29 7 230 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query1440 ordered_query1950 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_0463_0216 :
    rowColumnCheck integerGrams directData pair0463 216 = true :=
  row_decoded_column integerGrams directData pair0463 pair0216 216 pair_query0216.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0463 pair0216 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0463 pair0216 7 22 3 21 0 0 0 0 0 pair_query0463.permutations pair_query0216.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0463 pair0216 463 216 198 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0463 pair_query0216 holo_map198 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3
    21 22 4 1 13 24 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0544 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 21 3 22 194 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0490 ordered_query0223 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 3 21 7 194 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1477 ordered_query1414 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 3 7 4 1 34 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1363 (by decide +kernel) )) scalar065_10)

theorem coefficient_0463_0463 :
    rowColumnCheck integerGrams directData pair0463 463 = true :=
  row_decoded_column integerGrams directData pair0463 pair0463 463 pair_query0463.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0463 pair0463 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0463
    pair0463 7 22 7 22 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0463.permutations pair_query0463.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0463 pair0463 463 463 198 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0463 pair_query0463 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 22 22 0 0 7 22 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 22 7
    22 198 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0491 ordered_query0491 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 7 22 7 198 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1481
    ordered_query1481 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 7 7 0 0 22 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1496 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1481 (by decide +kernel) )) scalar056_13)

theorem coefficient_0463_0519 :
    rowColumnCheck integerGrams directData pair0463 519 = true :=
  row_decoded_column integerGrams directData pair0463 pair0519 519 pair_query0519.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0463 pair0519 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0463 pair0519 7 22 8 19 0 0 0 0 0 pair_query0463.permutations pair_query0519.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0463 pair0519 463 519 198 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0463 pair_query0519 holo_map198 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8
    19 22 192 2 25 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0702 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 19 8 22 6 2 4 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0488 ordered_query0558 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 8 19 7 6 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1482 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 8 7 192 2 11 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1493 ordered_query0543 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0328 (by decide +kernel) )) scalar065_10)

theorem coefficient_0463_0576 :
    rowColumnCheck integerGrams directData pair0463 576 = true :=
  row_decoded_column integerGrams directData pair0463 pair0576 576 pair_query0576.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0463 pair0576 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0463 pair0576 7 22 9 18 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0463.permutations
    pair_query0576.permutations (row_hnum_of_cached_queries integerGrams directData pair0463 pair0576 463 576 198 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0463
    pair_query0576 holo_map198 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 18 22 200 2 27 2 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0478 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    18 9 22 14 3 4 5 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0487 ordered_query0625 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 9 18 7 14 3 13 9 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1483
    ordered_query1213 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 9 7 200 2 11 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1492 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0463_0632 :
    rowColumnCheck integerGrams directData pair0463 632 = true :=
  row_decoded_column integerGrams directData pair0463 pair0632 632 pair_query0632.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0463 pair0632 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0463
    pair0632 7 22 10 17 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0463.permutations pair_query0632.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0463 pair0632 463 632 198 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0463 pair_query0632
    holo_map198 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 17 22 72 2 27 2 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0479 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0758 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    17 10 22 142 3 4 5 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0486 ordered_query0692 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 10 17 7 142 3 13 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1484
    ordered_query1146 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 10 7 72 2 11 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1491 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0330
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0463_0687 :
    rowColumnCheck integerGrams directData pair0463 687 = true :=
  row_decoded_column integerGrams directData pair0463 pair0687 687 pair_query0687.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0463 pair0687 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0463 pair0687 7 22 11 16 0 0 0 0 0 pair_query0463.permutations pair_query0687.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0463 pair0687 463 687 198 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0463 pair_query0687 holo_map198 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11
    16 22 64 1 33 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1324 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 16 11 22 134 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0485 ordered_query0759 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 11 16 7 134 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1485 ordered_query1079 mixed_map134 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 11 7 64 1 14 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0583 (by decide +kernel) )) scalar065_10)

theorem coefficient_0463_0905 :
    rowColumnCheck integerGrams directData pair0463 905 = true :=
  row_decoded_column integerGrams directData pair0463 pair0905 905 pair_query0905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0463 pair0905 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0463
    pair0905 7 22 15 20 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0463.permutations pair_query0905.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0463 pair0905 463 905 198 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0463 pair_query0905
    holo_map198 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 20 22 68 1 23 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0484 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0944 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    20 15 22 130 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0489 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 15 20 7 130 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1489
    ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 15 7 68 1 34 33 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1494 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1393
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0463_1426 :
    rowColumnCheck integerGrams directData pair0463 1426 = true :=
  row_decoded_column integerGrams directData pair0463 pair1426 1426 pair_query1426.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0463 pair1426 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0463 pair1426 7 22 26 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0463.permutations
    pair_query1426.permutations (row_hnum_of_cached_queries integerGrams directData pair0463 pair1426 463 1426 198 3 5 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0463
    pair_query1426 holo_map198 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 26 35 22 38 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0495 ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    35 26 22 224 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0504 ordered_query1764 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 26 35 7 224 3 17 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1500 ordered_query2352 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    35 26 7 38 2 23 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1509 ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0657 (by decide +kernel) )) scalar056_02)

theorem coefficient_0463_1503 :
    rowColumnCheck integerGrams directData pair0463 1503 = true :=
  row_decoded_column integerGrams directData pair0463 pair1503 1503 pair_query1503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0463 pair1503 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0463
    pair1503 7 22 28 33 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0463.permutations pair_query1503.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0463 pair1503 463 1503 198 3 5 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0463 pair_query1503 holo_map198
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 28 33 22 226 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0497 ordered_query2233 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 33 28 22 36 2 4 22 28 1
    (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0502 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 28 33 7 36 2 27 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1502
    ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 33 28 7 226 3 15 12
    18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1507 ordered_query1883 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282
    (by decide +kernel) )) scalar056_05)

theorem coefficient_0464_0222 :
    rowColumnCheck integerGrams directData pair0464 222 = true :=
  row_decoded_column integerGrams directData pair0464 pair0222 222 pair_query0222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0464 pair0222 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0464
    pair0222 7 23 3 27 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0464.permutations pair_query0222.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0464 pair0222 464 222 166 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0464 pair_query0222 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 27 23 4 1 13 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0472 ordered_query1832 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 27 3 23 162 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0496 ordered_query0224 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0057 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 3 27 7 162 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1544 ordered_query1816 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 27 3 7 4 1 5 3 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1568 ordered_query0208 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0203 (by decide +kernel) )) scalar036_02)

theorem coefficient_0464_0284 :
    rowColumnCheck integerGrams directData pair0464 284 = true :=
  row_decoded_column integerGrams directData pair0464 pair0284 284 pair_query0284.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0464 pair0284 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0464
    pair0284 7 23 4 26 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0464.permutations pair_query0284.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0464 pair0284 464 284 166 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0464 pair_query0284 holo_map166
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 26 23 128 1 11 15 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0473 ordered_query1765 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 26 4 23 38 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0495 ordered_query0291 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0113 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 23 4 26 7 38 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1545 ordered_query1749 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 26 4 7 128 1 5 1 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query1567 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0201 (by decide +kernel) )) scalar036_02)

theorem coefficient_0464_0345 :
    rowColumnCheck integerGrams directData pair0464 345 = true :=
  row_decoded_column integerGrams directData pair0464 pair0345 345 pair_query0345.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0464 pair0345 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0464 pair0345 7 23 5 25 0 0 0 0 0 pair_query0464.permutations pair_query0345.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0464 pair0345 464 345 166 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0464 pair_query0345 holo_map166 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5
    25 23 136 1 31 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query1698 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1255 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 25 5 23 46 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0494 ordered_query0358 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 5 25 7 46 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1546 ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 25 5 7 136 1 5 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1566 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0464_0405 :
    rowColumnCheck integerGrams directData pair0464 405 = true :=
  row_decoded_column integerGrams directData pair0464 pair0405 405 pair_query0405.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0464 pair0405 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0464 pair0405 7 23 6 24 0 0 0 0 0 pair_query0464.permutations pair_query0405.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0464 pair0405 464 405 166 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0464 pair_query0405 holo_map166 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6
    24 23 8 1 31 15 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query1631 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1255 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 24 6 23 174 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0493 ordered_query0425 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0074
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 6 24 7 174 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1547 ordered_query1615 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 24 6 7 8 1 5 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1565 ordered_query0409 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0221 (by decide +kernel) )) scalar065_10)

theorem coefficient_0464_0464 :
    rowColumnCheck integerGrams directData pair0464 464 = true :=
  row_decoded_column integerGrams directData pair0464 pair0464 464 pair_query0464.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0464 pair0464 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0464 pair0464 7 23 7 23 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0464.permutations
    pair_query0464.permutations (row_hnum_of_cached_queries integerGrams directData pair0464 pair0464 464 464 166 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0464
    pair_query0464 holo_map166 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 23 23 0 0 7 23 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0476 ordered_query1564 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0492 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 23 7 23 166 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0492 ordered_query0492 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 7 23 7 166 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query1548 ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23
    23 7 7 0 0 23 7 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query1564 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_1548 (by decide +kernel) )) scalar036_03)

theorem coefficient_0464_0700 :
    rowColumnCheck integerGrams directData pair0464 700 = true :=
  row_decoded_column integerGrams directData pair0464 pair0700 700 pair_query0700.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0464 pair0700 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0464 pair0700 7 23 11 29 0 0 0 0 0 pair_query0464.permutations pair_query0700.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0464 pair0700 464 700 166 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0464 pair_query0700 holo_map166 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 29
    23 64 1 33 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query1966 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1335 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 29 11 23 230 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0498 ordered_query0760 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 11 29 7 230 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1552 ordered_query1950 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 29 11 7 64 1 5 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1570 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0223 (by decide +kernel) )) scalar065_10)

theorem coefficient_0464_0913 :
    rowColumnCheck integerGrams directData pair0464 913 = true :=
  row_decoded_column integerGrams directData pair0464 pair0913 913 pair_query0913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0464 pair0913 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0464 pair0913 7 23 15 28 0 0 0 0 0 pair_query0464.permutations pair_query0913.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0464 pair0913 464 913 166 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0464 pair_query0913 holo_map166 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 28
    23 68 1 23 15 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query1899 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0935 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 28 15 23 226 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0497 ordered_query1028 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 15 28 7 226 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1556 ordered_query1883 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 28 15 7 68 1 5 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1569 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0233 (by decide +kernel) )) scalar065_10)

theorem coefficient_0464_1117 :
    rowColumnCheck integerGrams directData pair0464 1117 = true :=
  row_decoded_column integerGrams directData pair0464 pair1117 1117 pair_query1117.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0464 pair1117 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0464 pair1117 7 23 19 34 0 0 0 0 0 pair_query0464.permutations pair_query1117.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0464 pair1117 464 1117 166 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0464 pair_query1117 holo_map166 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    19 34 23 6 2 4 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0488 ordered_query2301 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 34 19 23 160 2 2 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0503 ordered_query1296 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 19 34 7 160 2 20 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1560 ordered_query2285
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 34 19 7 6 2 20 13 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1575 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) )) scalar065_10)

theorem coefficient_0464_1163 :
    rowColumnCheck integerGrams directData pair0464 1163 = true :=
  row_decoded_column integerGrams directData pair0464 pair1163 1163 pair_query1163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0464 pair1163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0464 pair1163 7 23 20 33 0 0 0 0 0 pair_query0464.permutations pair_query1163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0464 pair1163 464 1163 166 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0464 pair_query1163 holo_map166 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    20 33 23 130 2 2 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0489 ordered_query2234 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0081 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 33 20 23 36 2 4 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0502 ordered_query1363 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0137 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 20 33 7 36 2 20 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1561 ordered_query2218
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0573 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 23 33 20 7 130 2 20 11 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query1574 ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0571 (by decide +kernel) )) scalar065_10)

theorem coefficient_0465_0158 :
    rowColumnCheck integerGrams directData pair0465 158 = true :=
  row_decoded_column integerGrams directData pair0465 pair0158 158 pair_query0158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0465 pair0158 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0465 pair0158 7 24 2 27 0 0 0 0 0 pair_query0465.permutations pair_query0158.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0465 pair0158 465 158 174 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0465 pair_query0158 holo_map174 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2
    27 24 12 2 19 12 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query1833 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 27 2 24 162 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0496 ordered_query0158 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 2 27 7 162 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1610 ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 27 2 7 12 2 3 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1635 ordered_query0141 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0465_0283 :
    rowColumnCheck integerGrams directData pair0465 283 = true :=
  row_decoded_column integerGrams directData pair0465 pair0283 283 pair_query0283.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0465 pair0283 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0465 pair0283 7 24 4 25 0 0 0 0 0 pair_query0465.permutations pair_query0283.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0465 pair0283 465 283 174 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0465 pair_query0283 holo_map174 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4
    25 24 128 1 11 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query1699 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0465 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 25 4 24 46 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0494 ordered_query0292 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 4 25 7 46 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1612 ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 25 4 7 128 1 35 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1633 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1401 (by decide +kernel) )) scalar065_10)

theorem coefficient_0465_0346 :
    rowColumnCheck integerGrams directData pair0465 346 = true :=
  row_decoded_column integerGrams directData pair0465 pair0346 346 pair_query0346.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0465 pair0346 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0465
    pair0346 7 24 5 26 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0465.permutations pair_query0346.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0465 pair0346 465 346 174 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0465 pair_query0346
    holo_map174 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 26 24 136 1 31 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0474 ordered_query1766 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    26 5 24 38 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0495 ordered_query0359 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 5 26 7 38 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1613
    ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 26 5 7 136 1 25 21 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1634 ordered_query0342 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1021
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0465_0404 :
    rowColumnCheck integerGrams directData pair0465 404 = true :=
  row_decoded_column integerGrams directData pair0465 pair0404 404 pair_query0404.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0465 pair0404 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0465 pair0404 7 24 6 23 0 0 0 0 0 pair_query0465.permutations pair_query0404.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0465 pair0404 465 404 174 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0465 pair_query0404 holo_map174 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6
    23 24 8 1 31 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query1565 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1245 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 23 6 24 166 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0492 ordered_query0426 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0039
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 6 23 7 166 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1614 ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 23 6 7 8 1 15 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1631 ordered_query0409 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0621 (by decide +kernel) )) scalar065_10)

theorem coefficient_0465_0465 :
    rowColumnCheck integerGrams directData pair0465 465 = true :=
  row_decoded_column integerGrams directData pair0465 pair0465 465 pair_query0465.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0465 pair0465 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0465
    pair0465 7 24 7 24 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0465.permutations pair_query0465.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0465 pair0465 465 465 174 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0465 pair_query0465 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 24 24 0 0 7 24 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query1632 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0493 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 24 7
    24 174 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0493 ordered_query0493 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 7 24 7 174 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1615
    ordered_query1615 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 24 7 7 0 0 24 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1632 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1615 (by decide +kernel) )) scalar056_13)

theorem coefficient_0465_0644 :
    rowColumnCheck integerGrams directData pair0465 644 = true :=
  row_decoded_column integerGrams directData pair0465 pair0644 644 pair_query0644.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0465 pair0644 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0465
    pair0644 7 24 10 29 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0465.permutations pair_query0644.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0465 pair0644 465 644 174 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0465 pair_query0644 holo_map174
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 29 24 72 2 27 12 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0479 ordered_query1967 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 29 10 24 230 3 5 3 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0498 ordered_query0694 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 10 29 7 230 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1618 ordered_query1950
    mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 29 10 7 72 2 3 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1637 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0106 (by decide +kernel) )) scalar056_06)

theorem coefficient_0465_0861 :
    rowColumnCheck integerGrams directData pair0465 861 = true :=
  row_decoded_column integerGrams directData pair0465 pair0861 861 pair_query0861.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0465 pair0861 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0465 pair0861 7 24 14 28 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0465.permutations
    pair_query0861.permutations (row_hnum_of_cached_queries integerGrams directData pair0465 pair0861 465 861 174 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0465
    pair_query0861 holo_map174 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 28 24 76 2 23 12 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0483 ordered_query1900 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    28 14 24 226 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0497 ordered_query0962 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 14 28 7 226 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1622 ordered_query1883 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24
    28 14 7 76 2 3 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1636 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0110 (by decide +kernel) )) scalar056_02)

theorem coefficient_0465_1069 :
    rowColumnCheck integerGrams directData pair0465 1069 = true :=
  row_decoded_column integerGrams directData pair0465 pair1069 1069 pair_query1069.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0465 pair1069 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0465
    pair1069 7 24 18 34 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0465.permutations pair_query1069.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0465 pair1069 465 1069 174 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0465 pair_query1069
    holo_map174 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 18 34 24 14 3 4 17 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0487 ordered_query2302 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    34 18 24 160 2 2 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0503 ordered_query1230 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 18 34 7 160 2 23 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1626 ordered_query2285 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 24 34 18 7 14 3 14 9 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1642 ordered_query1213 mixed_map014 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_05)

theorem coefficient_0465_1162 :
    rowColumnCheck integerGrams directData pair0465 1162 = true :=
  row_decoded_column integerGrams directData pair0465 pair1162 1162 pair_query1162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0465 pair1162 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0465 pair1162 7 24 20 32 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0465.permutations
    pair_query1162.permutations (row_hnum_of_cached_queries integerGrams directData pair0465 pair1162 465 1162 174 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0465
    pair_query1162 holo_map174 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 32 24 130 2 2 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0489 ordered_query2168 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    32 20 24 44 3 4 17 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0501 ordered_query1364 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 20 32 7 44 3 14 9 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1628
    ordered_query2151 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 24 32 20 7 130 2 23 11 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1640 ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0655
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0466_0093 :
    rowColumnCheck integerGrams directData pair0466 93 = true :=
  row_decoded_column integerGrams directData pair0466 pair0093 93 pair_query0093.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0466 pair0093 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0466 pair0093 7 25 1 27 0 0 0 0 0 pair_query0466.permutations pair_query0093.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0466 pair0093 466 93 46 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0466 pair_query0093 holo_map046 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1 27 25
    140 2 19 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query1834 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0544 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 27 1 25 162 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0496 ordered_query0092 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0065
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 1 27 7 162 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1676 ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 27 1 7 140 2 3 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1702 ordered_query0074 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0092 (by decide +kernel) )) scalar065_10)

theorem coefficient_0466_0282 :
    rowColumnCheck integerGrams directData pair0466 282 = true :=
  row_decoded_column integerGrams directData pair0466 pair0282 282 pair_query0282.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0466 pair0282 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0466 pair0282 7 25 4 24 0 0 0 0 0 pair_query0466.permutations pair_query0282.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0466 pair0282 466 282 46 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0466 pair_query0282 holo_map046 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 24
    25 128 1 11 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query1633 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0475 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 24 4 25 174 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0493 ordered_query0293 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 4 24 7 174 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1679 ordered_query1615 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 24 4 7 128 1 25 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1699 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1001 (by decide +kernel) )) scalar065_10)

theorem coefficient_0466_0343 :
    rowColumnCheck integerGrams directData pair0466 343 = true :=
  row_decoded_column integerGrams directData pair0466 pair0343 343 pair_query0343.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0466 pair0343 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0466 pair0343 7 25 5 23 0 0 0 0 0 pair_query0466.permutations pair_query0343.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0466 pair0343 466 343 46 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0466 pair_query0343 holo_map046 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 23
    25 136 1 31 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query1566 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1245 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 23 5 25 166 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0492 ordered_query0360 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 5 23 7 166 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1680 ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 23 5 7 136 1 15 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1698 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0621 (by decide +kernel) )) scalar065_10)

theorem coefficient_0466_0407 :
    rowColumnCheck integerGrams directData pair0466 407 = true :=
  row_decoded_column integerGrams directData pair0466 pair0407 407 pair_query0407.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0466 pair0407 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0466
    pair0407 7 25 6 26 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0466.permutations pair_query0407.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0466 pair0407 466 407 46 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0466 pair_query0407 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 26 25 8 1 31 35 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0475 ordered_query1767 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 26 6 25 38 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0495 ordered_query0427 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0115
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 6 26 7 38 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1681 ordered_query1749 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 26 6 7 8 1 25 21 40 1 1 16493713984452837397192752825
    16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1701 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1021 (by decide +kernel) )) scalar036_01)

theorem coefficient_0466_0466 :
    rowColumnCheck integerGrams directData pair0466 466 = true :=
  row_decoded_column integerGrams directData pair0466 pair0466 466 pair_query0466.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0466 pair0466 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0466
    pair0466 7 25 7 25 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0466.permutations pair_query0466.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0466 pair0466 466 466 46 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0466 pair_query0466 holo_map046 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 25 25 0 0 7 25 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query1700 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0494 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 25 7 25 46 3 4 4 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0494 ordered_query0494 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 7 25 7 46 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1682 ordered_query1682 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 25 7 7 0 0 25 7 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1700 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1682 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0466_0587 :
    rowColumnCheck integerGrams directData pair0466 587 = true :=
  row_decoded_column integerGrams directData pair0466 pair0587 587 pair_query0587.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0466 pair0587 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0466 pair0587 7 25 9 29 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0466.permutations
    pair_query0587.permutations (row_hnum_of_cached_queries integerGrams directData pair0466 pair0587 466 587 46 3 4 5 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0466
    pair_query0587 holo_map046 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 29 25 200 2 27 12 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0478 ordered_query1968 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0768 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    29 9 25 230 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0498 ordered_query0628 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 9 29 7 230 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1684 ordered_query1950 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25
    29 9 7 200 2 3 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1704 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0106 (by decide +kernel) )) scalar056_02)

theorem coefficient_0466_0808 :
    rowColumnCheck integerGrams directData pair0466 808 = true :=
  row_decoded_column integerGrams directData pair0466 pair0808 808 pair_query0808.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0466 pair0808 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0466
    pair0808 7 25 13 28 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0466.permutations pair_query0808.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0466 pair0808 466 808 46 3 4 6 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0466 pair_query0808 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 28 25 204 2 23 12 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0482 ordered_query1901 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0656 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 28 13 25 226 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0497 ordered_query0896 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 13 28 7 226 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1688 ordered_query1883
    mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 28 13 7 204 2 3 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1703 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0110 (by decide +kernel) )) scalar056_06)

theorem coefficient_0466_1020 :
    rowColumnCheck integerGrams directData pair0466 1020 = true :=
  row_decoded_column integerGrams directData pair0466 pair1020 1020 pair_query1020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0466 pair1020 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0466 pair1020 7 25 17 34 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0466.permutations
    pair_query1020.permutations (row_hnum_of_cached_queries integerGrams directData pair0466 pair1020 466 1020 46 3 4 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0466
    pair_query1020 holo_map046 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 17 34 25 142 3 4 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0486 ordered_query2303 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    34 17 25 160 2 2 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0503 ordered_query1164 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 17 34 7 160 2 22 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1692 ordered_query2285 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 25 34 17 7 142 3 14 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1709 ordered_query1146 mixed_map142 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_0466_1161 :
    rowColumnCheck integerGrams directData pair0466 1161 = true :=
  row_decoded_column integerGrams directData pair0466 pair1161 1161 pair_query1161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0466 pair1161 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0466
    pair1161 7 25 20 31 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0466.permutations pair_query1161.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0466 pair1161 466 1161 46 3 4 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0466 pair_query1161 holo_map046
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 31 25 130 2 2 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0489 ordered_query2102 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 31 20 25 172 3 4 17 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0500 ordered_query1365 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 20 31 7 172 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1695 ordered_query2084
    mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 25 31 20 7 130 2 22 11 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1706 ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0627 (by decide +kernel) )) scalar056_06)

theorem coefficient_0467_0027 :
    rowColumnCheck integerGrams directData pair0467 27 = true :=
  row_decoded_column integerGrams directData pair0467 pair0027 27 pair_query0027.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair0027 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0467 pair0027 7 26 0 27 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0467.permutations
    pair_query0027.permutations (row_hnum_of_cached_queries integerGrams directData pair0467 pair0027 467 27 38 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0467
    pair_query0027 holo_map038 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 27 26 132 2 17 12 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0469 ordered_query1835 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0488 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    27 0 26 162 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0496 ordered_query0026 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 0 27 7 162 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1742
    ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 27 0 7 132 2 3 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1769 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0084
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0467_0281 :
    rowColumnCheck integerGrams directData pair0467 281 = true :=
  row_decoded_column integerGrams directData pair0467 pair0281 281 pair_query0281.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair0281 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0467 pair0281 7 26 4 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0467.permutations
    pair_query0281.permutations (row_hnum_of_cached_queries integerGrams directData pair0467 pair0281 467 281 38 2 4 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0467
    pair_query0281 holo_map038 holo_dim2 holo_nums2 entry_holo2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 23 26 128 1 11 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0473 ordered_query1567 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    23 4 26 166 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0492 ordered_query0294 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 4 23 7 166 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1746
    ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 23 4 7 128 1 15 1 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1765 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0601
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0467_0344 :
    rowColumnCheck integerGrams directData pair0467 344 = true :=
  row_decoded_column integerGrams directData pair0467 pair0344 344 pair_query0344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair0344 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0467 pair0344 7 26 5 24 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0467.permutations
    pair_query0344.permutations (row_hnum_of_cached_queries integerGrams directData pair0467 pair0344 467 344 38 2 4 2 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0467
    pair_query0344 holo_map038 holo_dim2 holo_nums2 entry_holo2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 24 26 136 1 31 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0474 ordered_query1634 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1265 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 24 5 26 174 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0493 ordered_query0361 mixed_map174
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 5 24 7 174 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1747 ordered_query1615 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 26 24 5 7 136 1 35 21 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1766 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1421 (by decide +kernel) )) scalar063_00)

theorem coefficient_0467_0406 :
    rowColumnCheck integerGrams directData pair0467 406 = true :=
  row_decoded_column integerGrams directData pair0467 pair0406 406 pair_query0406.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair0406 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0467 pair0406 7 26 6 25 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0467.permutations
    pair_query0406.permutations (row_hnum_of_cached_queries integerGrams directData pair0467 pair0406 467 406 38 2 4 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0467
    pair_query0406 holo_map038 holo_dim2 holo_nums2 entry_holo2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 25 26 8 1 31 25 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query0475 ordered_query1701 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    25 6 26 46 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0494 ordered_query0428 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 6 25 7 46 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1748
    ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 25 6 7 8 1 35 21 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1767 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1421
    (by decide +kernel) )) scalar063_00)

theorem coefficient_0467_0467 :
    rowColumnCheck integerGrams directData pair0467 467 = true :=
  row_decoded_column integerGrams directData pair0467 pair0467 467 pair_query0467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair0467 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0467
    pair0467 7 26 7 26 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0467.permutations pair_query0467.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0467 pair0467 467 467 38 2 4 4 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0467 pair_query0467 holo_map038 holo_dim2
    holo_nums2 entry_holo2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 26 26 0 0 7 26 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query1768 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0495 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 26 7 26 38 2 4 4 28 1
    1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0495 ordered_query0495 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0116
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 7 26 7 38 2 13 13 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1749 ordered_query1749 mixed_map038
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0377 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 26 7 7 0 0 26 7 67 1 1 4188847519137673949287250520
    4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1768 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1749 (by decide +kernel) ))
    scalar063_06)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
