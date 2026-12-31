/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First007/Proofs/ColumnBatches/Batch004.coefficient_0467_0529
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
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

theorem coefficient_0467_0529 :
    rowColumnCheck integerGrams directData pair0467 529 = true :=
  row_decoded_column integerGrams directData pair0467 pair0529 529 pair_query0529.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair0529 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0467 pair0529 7 26 8 29 0 0 0 0 0 pair_query0467.permutations pair_query0529.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0467 pair0529 467 529 38 2 4 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0467 pair_query0529 holo_map038 holo_dim2 holo_nums2 entry_holo2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8 29
    26 192 2 25 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query1969 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0712 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 29 8 26 230 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0498 ordered_query0562 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 8 29 7 230 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1750 ordered_query1950 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 29 8 7 192 2 3 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1771 ordered_query0543 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0104 (by decide +kernel) )) scalar065_10)

theorem coefficient_0467_0754 :
    rowColumnCheck integerGrams directData pair0467 754 = true :=
  row_decoded_column integerGrams directData pair0467 pair0754 754 pair_query0754.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair0754 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0467 pair0754 7 26 12 28 0 0 0 0 0 pair_query0467.permutations pair_query0754.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0467 pair0754 467 754 38 2 4 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query0467 pair_query0754 holo_map038 holo_dim2 holo_nums2 entry_holo2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12 28
    26 196 2 21 12 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query1902 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0600 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 28 12 26 226 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0497 ordered_query0830 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 12 28 7 226 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1754 ordered_query1883 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 28 12 7 196 2 3 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1770 ordered_query0811 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0108 (by decide +kernel) )) scalar065_10)

theorem coefficient_0467_0970 :
    rowColumnCheck integerGrams directData pair0467 970 = true :=
  row_decoded_column integerGrams directData pair0467 pair0970 970 pair_query0970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair0970 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0467 pair0970 7 26 16 34 0 0 0 0 0 pair_query0467.permutations pair_query0970.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0467 pair0970 467 970 38 2 4 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0467 pair_query0970 holo_map038 holo_dim2 holo_nums2 entry_holo2_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    16 34 26 134 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0485 ordered_query2304 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 34 16 26 160 2 2 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0503 ordered_query1098 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 16 34 7 160 2 21 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1758 ordered_query2285
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 34 16 7 134 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1776 ordered_query1079 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_0467_1160 :
    rowColumnCheck integerGrams directData pair0467 1160 = true :=
  row_decoded_column integerGrams directData pair0467 pair1160 1160 pair_query1160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair1160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0467 pair1160 7 26 20 30 0 0 0 0 0 pair_query0467.permutations pair_query1160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0467 pair1160 467 1160 38 2 4 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0467 pair_query1160 holo_map038 holo_dim2 holo_nums2 entry_holo2_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    20 30 26 130 2 2 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0489 ordered_query2036 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0080 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 30 20 26 164 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0499 ordered_query1366 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 20 30 7 164 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1762 ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 30 20 7 130 2 21 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1772 ordered_query1347 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0599 (by decide +kernel) )) scalar065_10)

theorem coefficient_0467_1212 :
    rowColumnCheck integerGrams directData pair0467 1212 = true :=
  row_decoded_column integerGrams directData pair0467 pair1212 1212 pair_query1212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair1212 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0467
    pair1212 7 26 21 36 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0467.permutations pair_query1212.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0467 pair1212 467 1212 38 2 4 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0467 pair_query1212 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 21 36 26 194 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0490 ordered_query2438 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 36 21 26 228 3 5 17 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0505 ordered_query1433 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 21 36 7 228 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1763 ordered_query2419
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 36 21 7 194 3 14 12 18 1 (-1)
    (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1778 ordered_query1414 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_0467_1256 :
    rowColumnCheck integerGrams directData pair0467 1256 = true :=
  row_decoded_column integerGrams directData pair0467 pair1256 1256 pair_query1256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair1256 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0467 pair1256 7 26 22 35 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0467.permutations
    pair_query1256.permutations (row_hnum_of_cached_queries integerGrams directData pair0467 pair1256 467 1256 38 2 4 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0467
    pair_query1256 holo_map038 holo_dim2 holo_nums2 entry_holo2_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 22 35 26 198 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0491 ordered_query2371 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    35 22 26 224 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0504 ordered_query1500 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 22 35 7 224 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1764 ordered_query2352 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    35 22 7 198 3 14 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1777 ordered_query1481 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_0467_1931 :
    rowColumnCheck integerGrams directData pair0467 1931 = true :=
  row_decoded_column integerGrams directData pair0467 pair1931 1931 pair_query1931.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair1931 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0467 pair1931 7 26 41 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0467.permutations
    pair_query1931.permutations (row_hnum_of_cached_queries integerGrams directData pair0467 pair1931 467 1931 38 2 4 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0467
    pair_query1931 holo_map038 holo_dim2 holo_nums2 entry_holo2_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 41 45 26 129 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0510 ordered_query3041 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    45 41 26 167 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0514 ordered_query2773 mixed_map167 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 41 45 7 167 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1783
    ordered_query3022 mixed_map167 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 45 41 7 129 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1787 ordered_query2754 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0467_2146 :
    rowColumnCheck integerGrams directData pair0467 2146 = true :=
  row_decoded_column integerGrams directData pair0467 pair2146 2146 pair_query2146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair2146 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0467 pair2146 7 26 51 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0467.permutations
    pair_query2146.permutations (row_hnum_of_cached_queries integerGrams directData pair0467 pair2146 467 2146 38 2 4 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0467
    pair_query2146 holo_map038 holo_dim2 holo_nums2 entry_holo2_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 51 55 26 145 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0520 ordered_query3711 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    55 51 26 183 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0524 ordered_query3443 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 51 55 7 183 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1793
    ordered_query3692 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 55 51 7 145 2 6 11 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1797 ordered_query3424 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0179
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0467_2261 :
    rowColumnCheck integerGrams directData pair0467 2261 = true :=
  row_decoded_column integerGrams directData pair0467 pair2261 2261 pair_query2261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0467 pair2261 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0467 pair2261 7 26 61 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0467.permutations
    pair_query2261.permutations (row_hnum_of_cached_queries integerGrams directData pair0467 pair2261 467 2261 38 2 4 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0467
    pair_query2261 holo_map038 holo_dim2 holo_nums2 entry_holo2_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 61 65 26 144 2 2 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0530 ordered_query4381 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 65 61 26 182 4 0 4 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0534 ordered_query4113 mixed_map182 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0004 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26 61 65 7 182 4 1 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1803 ordered_query4362 mixed_map182 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0011 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 26
    65 61 7 144 2 6 11 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1807 ordered_query4094 First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0179 (by decide +kernel) )) scalar063_05)

theorem coefficient_0468_0026 :
    rowColumnCheck integerGrams directData pair0468 26 = true :=
  row_decoded_column integerGrams directData pair0468 pair0026 26 pair_query0026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair0026 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0468 pair0026 7 27 0 26 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0468.permutations
    pair_query0026.permutations (row_hnum_of_cached_queries integerGrams directData pair0468 pair0026 468 26 162 2 2 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0468
    pair_query0026 holo_map162 holo_dim2 holo_nums2 entry_holo2_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 26 27 132 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0469 ordered_query1769 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    26 0 27 38 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0495 ordered_query0027 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 0 26 7 38 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query1809
    ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 26 0 7 132 2 12 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1835 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0336
    (by decide +kernel) )) scalar063_04)

theorem coefficient_0468_0091 :
    rowColumnCheck integerGrams directData pair0468 91 = true :=
  row_decoded_column integerGrams directData pair0468 pair0091 91 pair_query0091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair0091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0468 pair0091 7 27 1 25 0 0 0 0 0 pair_query0468.permutations pair_query0091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0468 pair0091 468 91 162 2 2 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0468 pair_query0091 holo_map162 holo_dim2 holo_nums2 entry_holo2_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1
    25 27 140 2 19 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query1702 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 25 1 27 46 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0494 ordered_query0094 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 1 25 7 46 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1810 ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 25 1 7 140 2 12 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1834 ordered_query0074 mixed_map140
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0344 (by decide +kernel) )) scalar065_10)

theorem coefficient_0468_0155 :
    rowColumnCheck integerGrams directData pair0468 155 = true :=
  row_decoded_column integerGrams directData pair0468 pair0155 155 pair_query0155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair0155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0468 pair0155 7 27 2 24 0 0 0 0 0 pair_query0468.permutations pair_query0155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0468 pair0155 468 155 162 2 2 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0468 pair_query0155 holo_map162 holo_dim2 holo_nums2 entry_holo2_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2
    24 27 12 2 19 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query1635 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 24 2 27 174 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0493 ordered_query0161 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0072
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 2 24 7 174 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1811 ordered_query1615 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 24 2 7 12 2 12 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1833 ordered_query0141 mixed_map012
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0344 (by decide +kernel) )) scalar065_10)

theorem coefficient_0468_0218 :
    rowColumnCheck integerGrams directData pair0468 218 = true :=
  row_decoded_column integerGrams directData pair0468 pair0218 218 pair_query0218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair0218 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0468 pair0218 7 27 3 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query0468.permutations
    pair_query0218.permutations (row_hnum_of_cached_queries integerGrams directData pair0468 pair0218 468 218 162 2 2 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query0468
    pair_query0218 holo_map162 holo_dim2 holo_nums2 entry_holo2_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 23 27 4 1 13 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query0472 ordered_query1568 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0525 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    23 3 27 166 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query0492 ordered_query0228 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 3 23 7 166 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1812
    ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 23 3 7 4 1 15 3 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query1832 ordered_query0208 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0603
    (by decide +kernel) )) scalar063_03)

theorem coefficient_0468_0468 :
    rowColumnCheck integerGrams directData pair0468 468 = true :=
  row_decoded_column integerGrams directData pair0468 pair0468 468 pair_query0468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair0468 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0468
    pair0468 7 27 7 27 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query0468.permutations pair_query0468.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0468 pair0468 468 468 162 2 2 2 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query0468 pair_query0468 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 27 27 0 0 7 27 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query1836 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 27 7
    27 162 2 2 2 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query0496 ordered_query0496 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 7 27 7 162 2 11 11 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1816
    ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 27 7 7 0 0 27 7 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query1836 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1816 (by decide +kernel) )) scalar063_06)

theorem coefficient_0468_0699 :
    rowColumnCheck integerGrams directData pair0468 699 = true :=
  row_decoded_column integerGrams directData pair0468 pair0699 699 pair_query0699.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair0699 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0468 pair0699 7 27 11 28 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0468.permutations
    pair_query0699.permutations (row_hnum_of_cached_queries integerGrams directData pair0468 pair0699 468 699 162 2 2 3 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0468
    pair_query0699 holo_map162 holo_dim2 holo_nums2 entry_holo2_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 28 27 64 1 33 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0480 ordered_query1903 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1345 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 28 11 27 226 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0497 ordered_query0764 mixed_map226
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 11 28 7 226 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1820 ordered_query1883 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 28 11 7 64 1 35 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1837 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1423 (by decide +kernel) )) scalar063_00)

theorem coefficient_0468_0914 :
    rowColumnCheck integerGrams directData pair0468 914 = true :=
  row_decoded_column integerGrams directData pair0468 pair0914 914 pair_query0914.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair0914 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0468 pair0914 7 27 15 29 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query0468.permutations
    pair_query0914.permutations (row_hnum_of_cached_queries integerGrams directData pair0468 pair0914 468 914 162 2 2 4 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query0468
    pair_query0914 holo_map162 holo_dim2 holo_nums2 entry_holo2_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 29 27 68 1 23 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query0484 ordered_query1970 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0955 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 29 15 27 230 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query0498 ordered_query1032 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 15 29 7 230 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1824 ordered_query1950 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 27 29 15 7 68 1 25 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1838 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1033 (by decide +kernel) )) scalar063_00)

theorem coefficient_0468_0969 :
    rowColumnCheck integerGrams directData pair0468 969 = true :=
  row_decoded_column integerGrams directData pair0468 pair0969 969 pair_query0969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair0969 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0468 pair0969 7 27 16 33 0 0 0 0 0 pair_query0468.permutations pair_query0969.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0468 pair0969 468 969 162 2 2 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0468 pair_query0969 holo_map162 holo_dim2 holo_nums2 entry_holo2_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    16 33 27 134 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0485 ordered_query2238 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 33 16 27 36 2 4 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0502 ordered_query1099 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 16 33 7 36 2 21 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1825 ordered_query2218
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 33 16 7 134 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query1842 ordered_query1079 mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_0468_1018 :
    rowColumnCheck integerGrams directData pair0468 1018 = true :=
  row_decoded_column integerGrams directData pair0468 pair1018 1018 pair_query1018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair1018 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0468
    pair1018 7 27 17 32 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query0468.permutations pair_query1018.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0468 pair1018 468 1018 162 2 2 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query0468 pair_query1018 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 17 32 27 142 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query0486 ordered_query2171 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 32 17 27 44 3 4 16 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query0501 ordered_query1166 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 17 32 7 44 3 15 9 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1826 ordered_query2151
    mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 32 17 7 142 3 15 9 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1841 ordered_query1146 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_01)

theorem coefficient_0468_1066 :
    rowColumnCheck integerGrams directData pair0468 1066 = true :=
  row_decoded_column integerGrams directData pair0468 pair1066 1066 pair_query1066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair1066 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair0468 pair1066 7 27 18 31 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query0468.permutations
    pair_query1066.permutations (row_hnum_of_cached_queries integerGrams directData pair0468 pair1066 468 1066 162 2 2 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query0468
    pair_query1066 holo_map162 holo_dim2 holo_nums2 entry_holo2_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 18 31 27 14 3 4 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query0487 ordered_query2104 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    31 18 27 172 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query0500 ordered_query1233 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 18 31 7 172 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1827 ordered_query2084 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    31 18 7 14 3 15 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1840 ordered_query1213 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_0468_1113 :
    rowColumnCheck integerGrams directData pair0468 1113 = true :=
  row_decoded_column integerGrams directData pair0468 pair1113 1113 pair_query1113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair1113 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0468 pair1113 7 27 19 30 0 0 0 0 0 pair_query0468.permutations pair_query1113.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0468 pair1113 468 1113 162 2 2 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query0468 pair_query1113 holo_map162 holo_dim2 holo_nums2 entry_holo2_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    19 30 27 6 2 4 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0488 ordered_query2037 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0136 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 30 19 27 164 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0499 ordered_query1300 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 19 30 7 164 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1828 ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 30 19 7 6 2 21 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1839 ordered_query1280 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0601 (by decide +kernel) )) scalar065_10)

theorem coefficient_0468_1905 :
    rowColumnCheck integerGrams directData pair0468 1905 = true :=
  row_decoded_column integerGrams directData pair0468 pair1905 1905 pair_query1905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair1905 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0468 pair1905 7 27 40 45 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0468.permutations
    pair_query1905.permutations (row_hnum_of_cached_queries integerGrams directData pair0468 pair1905 468 1905 162 2 2 5 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0468
    pair_query1905 holo_map162 holo_dim2 holo_nums2 entry_holo2_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 40 45 27 5 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0509 ordered_query3042 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    45 40 27 167 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0514 ordered_query2707 mixed_map167 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 40 45 7 167 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1849
    ordered_query3022 mixed_map167 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 45 40 7 5 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1854 ordered_query2687 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0468_2130 :
    rowColumnCheck integerGrams directData pair0468 2130 = true :=
  row_decoded_column integerGrams directData pair0468 pair2130 2130 pair_query2130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair2130 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0468 pair2130 7 27 50 55 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0468.permutations
    pair_query2130.permutations (row_hnum_of_cached_queries integerGrams directData pair0468 pair2130 468 2130 162 2 2 6 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0468
    pair_query2130 holo_map162 holo_dim2 holo_nums2 entry_holo2_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 50 55 27 21 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0519 ordered_query3712 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    55 50 27 183 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0524 ordered_query3377 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 50 55 7 183 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1859
    ordered_query3692 mixed_map183 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 55 50 7 21 2 6 13 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1864 ordered_query3357 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0181
    (by decide +kernel) )) scalar063_05)

theorem coefficient_0468_2255 :
    rowColumnCheck integerGrams directData pair0468 2255 = true :=
  row_decoded_column integerGrams directData pair0468 pair2255 2255 pair_query2255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0468 pair2255 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0468 pair2255 7 27 60 65 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query0468.permutations
    pair_query2255.permutations (row_hnum_of_cached_queries integerGrams directData pair0468 pair2255 468 2255 162 2 2 7 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query0468
    pair_query2255 holo_map162 holo_dim2 holo_nums2 entry_holo2_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 60 65 27 20 2 4 15 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query0529 ordered_query4382 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0127 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 65 60 27 182 4 0 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query0534 ordered_query4047 mixed_map182 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0003 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27 60 65 7 182 4 2 5 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query1869 ordered_query4362 mixed_map182 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0017 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 27
    65 60 7 20 2 6 13 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query1874 ordered_query4027 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0181 (by decide +kernel) )) scalar063_05)

theorem coefficient_0469_0224 :
    rowColumnCheck integerGrams directData pair0469 224 = true :=
  row_decoded_column integerGrams directData pair0469 pair0224 224 pair_query0224.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0469 pair0224 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0469 pair0224 7 28 3 29 0 0 0 0 0 pair_query0469.permutations pair_query0224.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0469 pair0224 469 224 226 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0469 pair_query0224 holo_map226 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3
    29 28 4 1 13 35 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query1971 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0555 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 29 3 28 230 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0498 ordered_query0229 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0090
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 3 29 7 230 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1879 ordered_query1950 mixed_map230 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 29 3 7 4 1 25 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1905 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1003 (by decide +kernel) )) scalar065_10)

theorem coefficient_0469_0469 :
    rowColumnCheck integerGrams directData pair0469 469 = true :=
  row_decoded_column integerGrams directData pair0469 pair0469 469 pair_query0469.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0469 pair0469 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0469
    pair0469 7 28 7 28 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0469.permutations pair_query0469.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0469 pair0469 469 469 226 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0469 pair_query0469 holo_map226
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 28 28 0 0 7 28 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query1904 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0497 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 28 7
    28 226 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0497 ordered_query0497 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 7 28 7 226 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1883
    ordered_query1883 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 28 7 7 0 0 28 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1904 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1883 (by decide +kernel) )) scalar056_13)

theorem coefficient_0469_0698 :
    rowColumnCheck integerGrams directData pair0469 698 = true :=
  row_decoded_column integerGrams directData pair0469 pair0698 698 pair_query0698.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0469 pair0698 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0469
    pair0698 7 28 11 27 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0469.permutations pair_query0698.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0469 pair0698 469 698 226 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0469 pair_query0698
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 27 28 64 1 33 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0480 ordered_query1837 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1355 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    27 11 28 162 2 2 3 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0496 ordered_query0765 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 11 27 7 162 2 12 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1887
    ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0347 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 27 11 7 64 1 25 23 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1903 ordered_query0744 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1023
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0469_0752 :
    rowColumnCheck integerGrams directData pair0469 752 = true :=
  row_decoded_column integerGrams directData pair0469 pair0752 752 pair_query0752.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0469 pair0752 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0469 pair0752 7 28 12 26 0 0 0 0 0 pair_query0469.permutations pair_query0752.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0469 pair0752 469 752 226 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0469 pair_query0752 holo_map226 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 12
    26 28 196 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0481 ordered_query1770 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0591 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 26 12 28 38 2 4 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0495 ordered_query0832 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 12 26 7 38 2 18 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1888 ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0517 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 26 12 7 196 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1902 ordered_query0811
    mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) )) scalar065_10)

theorem coefficient_0469_0805 :
    rowColumnCheck integerGrams directData pair0469 805 = true :=
  row_decoded_column integerGrams directData pair0469 pair0805 805 pair_query0805.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0469 pair0805 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0469
    pair0805 7 28 13 25 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0469.permutations pair_query0805.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0469 pair0805 469 805 226 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0469 pair_query0805
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 25 28 204 2 23 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0482 ordered_query1703 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 25 13 28 46 3 4 6 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0494 ordered_query0899 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0078
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 13 25 7 46 3 12 9 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1889 ordered_query1682 mixed_map046
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 25 13 7 204 2 12 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1901 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) )) scalar056_06)

theorem coefficient_0469_0857 :
    rowColumnCheck integerGrams directData pair0469 857 = true :=
  row_decoded_column integerGrams directData pair0469 pair0857 857 pair_query0857.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0469 pair0857 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0469 pair0857 7 28 14 24 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0469.permutations
    pair_query0857.permutations (row_hnum_of_cached_queries integerGrams directData pair0469 pair0857 469 857 226 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0469
    pair_query0857 holo_map226 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 24 28 76 2 23 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0483 ordered_query1636 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    24 14 28 174 3 4 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0493 ordered_query0966 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 14 24 7 174 3 12 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1890
    ordered_query1615 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 24 14 7 76 2 12 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1900 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0469_0908 :
    rowColumnCheck integerGrams directData pair0469 908 = true :=
  row_decoded_column integerGrams directData pair0469 pair0908 908 pair_query0908.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0469 pair0908 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0469 pair0908 7 28 15 23 0 0 0 0 0 pair_query0469.permutations pair_query0908.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0469 pair0908 469 908 226 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0469 pair_query0908 holo_map226 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15
    23 28 68 1 23 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query1569 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0925 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 23 15 28 166 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0492 ordered_query1033 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 15 23 7 166 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1891 ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 23 15 7 68 1 15 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1899 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0633 (by decide +kernel) )) scalar065_10)

theorem coefficient_0469_1119 :
    rowColumnCheck integerGrams directData pair0469 1119 = true :=
  row_decoded_column integerGrams directData pair0469 pair1119 1119 pair_query1119.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0469 pair1119 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0469 pair1119 7 28 19 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0469.permutations
    pair_query1119.permutations (row_hnum_of_cached_queries integerGrams directData pair0469 pair1119 469 1119 226 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0469
    pair_query1119 holo_map226 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 19 36 28 6 2 4 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0488 ordered_query2440 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    36 19 28 228 3 5 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0505 ordered_query1301 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 19 36 7 228 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1895 ordered_query2419 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28
    36 19 7 6 2 22 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1912 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0629 (by decide +kernel) )) scalar056_02)

theorem coefficient_0469_1254 :
    rowColumnCheck integerGrams directData pair0469 1254 = true :=
  row_decoded_column integerGrams directData pair0469 pair1254 1254 pair_query1254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0469 pair1254 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0469
    pair1254 7 28 22 33 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0469.permutations pair_query1254.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0469 pair1254 469 1254 226 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0469 pair_query1254
    holo_map226 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 22 33 28 198 3 5 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query0491 ordered_query2239 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    33 22 28 36 2 4 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0502 ordered_query1502 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 28 22 33 7 36 2 22 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1898 ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0629 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 28 33 22 7 198 3 15 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1909 ordered_query1481 mixed_map198 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_05)

theorem coefficient_0470_0223 :
    rowColumnCheck integerGrams directData pair0470 223 = true :=
  row_decoded_column integerGrams directData pair0470 pair0223 223 pair_query0223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0470 pair0223 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0470 pair0223 7 29 3 28 0 0 0 0 0 pair_query0470.permutations pair_query0223.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0470 pair0223 470 223 230 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0470 pair_query0223 holo_map230 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3
    28 29 4 1 13 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0472 ordered_query1905 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0545 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 28 3 29 226 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0497 ordered_query0230 mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0108
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 3 28 7 226 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1946 ordered_query1883 mixed_map226 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 28 3 7 4 1 35 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1971 ordered_query0208 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1403 (by decide +kernel) )) scalar065_10)

theorem coefficient_0470_0470 :
    rowColumnCheck integerGrams directData pair0470 470 = true :=
  row_decoded_column integerGrams directData pair0470 pair0470 470 pair_query0470.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0470 pair0470 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0470
    pair0470 7 29 7 29 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0470.permutations pair_query0470.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0470 pair0470 470 470 230 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0470 pair_query0470 holo_map230
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 29 29 0 0 7 29 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query1972 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 29 7
    29 230 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0498 ordered_query0498 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 7 29 7 230 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1950
    ordered_query1950 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 29 7 7 0 0 29 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1972 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_1950 (by decide +kernel) )) scalar056_13)

theorem coefficient_0470_0526 :
    rowColumnCheck integerGrams directData pair0470 526 = true :=
  row_decoded_column integerGrams directData pair0470 pair0526 526 pair_query0526.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0470 pair0526 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0470 pair0526 7 29 8 26 0 0 0 0 0 pair_query0470.permutations pair_query0526.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0470 pair0526 470 526 230 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0470 pair_query0526 holo_map230 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 8
    26 29 192 2 25 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0477 ordered_query1771 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0703 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 26 8 29 38 2 4 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0495 ordered_query0565 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0120 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 8 26 7 38 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1951 ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 26 8 7 192 2 12 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1969 ordered_query0543 mixed_map192
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0356 (by decide +kernel) )) scalar065_10)

theorem coefficient_0470_0583 :
    rowColumnCheck integerGrams directData pair0470 583 = true :=
  row_decoded_column integerGrams directData pair0470 pair0583 583 pair_query0583.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0470 pair0583 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0470 pair0583 7 29 9 25 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0470.permutations
    pair_query0583.permutations (row_hnum_of_cached_queries integerGrams directData pair0470 pair0583 470 583 230 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0470
    pair_query0583 holo_map230 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 25 29 200 2 27 3 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0478 ordered_query1704 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    25 9 29 46 3 4 5 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0494 ordered_query0632 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 9 25 7 46 3 13 9 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1952
    ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 25 9 7 200 2 12 22 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1968 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358
    (by decide +kernel) )) scalar056_02)

theorem coefficient_0470_0639 :
    rowColumnCheck integerGrams directData pair0470 639 = true :=
  row_decoded_column integerGrams directData pair0470 pair0639 639 pair_query0639.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0470 pair0639 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0470
    pair0639 7 29 10 24 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0470.permutations pair_query0639.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0470 pair0639 470 639 230 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0470 pair_query0639
    holo_map230 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 24 29 72 2 27 3 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0479 ordered_query1637 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0759 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    24 10 29 174 3 4 5 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0493 ordered_query0699 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 10 24 7 174 3 13 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1953
    ordered_query1615 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 24 10 7 72 2 12 22 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1967 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0358
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0470_0694 :
    rowColumnCheck integerGrams directData pair0470 694 = true :=
  row_decoded_column integerGrams directData pair0470 pair0694 694 pair_query0694.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0470 pair0694 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0470 pair0694 7 29 11 23 0 0 0 0 0 pair_query0470.permutations pair_query0694.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0470 pair0694 470 694 230 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0470 pair_query0694 holo_map230 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11
    23 29 64 1 33 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query1570 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1325 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 23 11 29 166 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0492 ordered_query0766 mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 11 23 7 166 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1954 ordered_query1548 mixed_map166 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 23 11 7 64 1 15 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1966 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0623 (by decide +kernel) )) scalar065_10)

theorem coefficient_0470_0912 :
    rowColumnCheck integerGrams directData pair0470 912 = true :=
  row_decoded_column integerGrams directData pair0470 pair0912 912 pair_query0912.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0470 pair0912 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0470
    pair0912 7 29 15 27 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0470.permutations pair_query0912.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0470 pair0912 470 912 230 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0470 pair_query0912
    holo_map230 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 27 29 68 1 23 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0484 ordered_query1838 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0945 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    27 15 29 162 2 2 4 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0496 ordered_query1034 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 15 27 7 162 2 13 11 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1958
    ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0375 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 27 15 7 68 1 35 33 40 (-1) (-1)
    16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query1970 ordered_query1012 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1433
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0470_1118 :
    rowColumnCheck integerGrams directData pair0470 1118 = true :=
  row_decoded_column integerGrams directData pair0470 pair1118 1118 pair_query1118.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0470 pair1118 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0470
    pair1118 7 29 19 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0470.permutations pair_query1118.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0470 pair1118 470 1118 230 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0470 pair_query1118
    holo_map230 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 19 35 29 6 2 4 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0488 ordered_query2374 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 35 19 29 224 3 6 16 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0504 ordered_query1302 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 19 35 7 224 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1962 ordered_query2352
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 35 19 7 6 2 23 13 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1978 ordered_query1280 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) )) scalar056_06)

theorem coefficient_0470_1209 :
    rowColumnCheck integerGrams directData pair0470 1209 = true :=
  row_decoded_column integerGrams directData pair0470 pair1209 1209 pair_query1209.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0470 pair1209 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0470 pair1209 7 29 21 33 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0470.permutations
    pair_query1209.permutations (row_hnum_of_cached_queries integerGrams directData pair0470 pair1209 470 1209 230 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0470
    pair_query1209 holo_map230 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 21 33 29 194 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0490 ordered_query2240 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    33 21 29 36 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0502 ordered_query1436 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 29 21 33 7 36 2 23 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1964 ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 29 33 21 7 194 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1976 ordered_query1414 mixed_map194 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_0471_0229 :
    rowColumnCheck integerGrams directData pair0471 229 = true :=
  row_decoded_column integerGrams directData pair0471 pair0229 229 pair_query0229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0471 pair0229 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0471
    pair0229 7 30 3 34 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0471.permutations pair_query0229.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0471 pair0229 471 229 164 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0471 pair_query0229 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 3 34 30 4 1 13 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0472 ordered_query2308 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 34 3 30 160 2 2 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0503 ordered_query0231 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 3 34 7 160 2 10 11 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2013
    ordered_query2285 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0291 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 34 3 7 4 1 6 3 40 1 1
    418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2044 ordered_query0208 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0243 (by decide +kernel)
    )) scalar036_02)

theorem coefficient_0471_0291 :
    rowColumnCheck integerGrams directData pair0471 291 = true :=
  row_decoded_column integerGrams directData pair0471 pair0291 291 pair_query0291.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0471 pair0291 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0471
    pair0291 7 30 4 33 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query0471.permutations pair_query0291.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0471 pair0291 471 291 164 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query0471 pair_query0291 holo_map164
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 33 30 128 1 11 16 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query0473 ordered_query2241 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 33 4 30 36 2 4 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query0502 ordered_query0298 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 4 33 7 36 2 10 13 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2014
    ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0293 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 33 4 7 128 1 6 1 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2043 ordered_query0275 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0241
    (by decide +kernel) )) scalar036_02)

theorem coefficient_0471_0352 :
    rowColumnCheck integerGrams directData pair0471 352 = true :=
  row_decoded_column integerGrams directData pair0471 pair0352 352 pair_query0352.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0471 pair0352 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0471 pair0352 7 30 5 32 0 0 0 0 0 pair_query0471.permutations pair_query0352.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0471 pair0352 471 352 164 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0471 pair_query0352 holo_map164 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5
    32 30 136 1 31 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query2174 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1256 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 32 5 30 44 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0501 ordered_query0365 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 5 32 7 44 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2015 ordered_query2151 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 32 5 7 136 1 6 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2042 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0261 (by decide +kernel) )) scalar065_10)

theorem coefficient_0471_0412 :
    rowColumnCheck integerGrams directData pair0471 412 = true :=
  row_decoded_column integerGrams directData pair0471 pair0412 412 pair_query0412.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0471 pair0412 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0471 pair0412 7 30 6 31 0 0 0 0 0 pair_query0471.permutations pair_query0412.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0471 pair0412 471 412 164 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0471 pair_query0412 holo_map164 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6
    31 30 8 1 31 16 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query2107 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1256 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 31 6 30 172 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0500 ordered_query0432 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0074
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 6 31 7 172 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2016 ordered_query2084 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 31 6 7 8 1 6 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2041 ordered_query0409 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0261 (by decide +kernel) )) scalar065_10)

theorem coefficient_0471_0471 :
    rowColumnCheck integerGrams directData pair0471 471 = true :=
  row_decoded_column integerGrams directData pair0471 pair0471 471 pair_query0471.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0471 pair0471 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0471 pair0471 7 30 7 30 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query0471.permutations
    pair_query0471.permutations (row_hnum_of_cached_queries integerGrams directData pair0471 pair0471 471 471 164 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query0471
    pair_query0471 holo_map164 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 30 30 0 0 7 30 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query0476 ordered_query2040 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0499 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 30 7 30 164 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query0499 ordered_query0499 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 7 30 7 164 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2017 ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30
    30 7 7 0 0 30 7 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2040 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2017 (by decide +kernel) )) scalar036_03)

theorem coefficient_0471_0707 :
    rowColumnCheck integerGrams directData pair0471 707 = true :=
  row_decoded_column integerGrams directData pair0471 pair0707 707 pair_query0707.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0471 pair0707 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0471 pair0707 7 30 11 36 0 0 0 0 0 pair_query0471.permutations pair_query0707.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0471 pair0707 471 707 164 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0471 pair_query0707 holo_map164 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 11 36
    30 64 1 33 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0480 ordered_query2442 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1336 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 36 11 30 228 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0505 ordered_query0767 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 11 36 7 228 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2021 ordered_query2419 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 36 11 7 64 1 6 23 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2046 ordered_query0744 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0263 (by decide +kernel) )) scalar065_10)

theorem coefficient_0471_0920 :
    rowColumnCheck integerGrams directData pair0471 920 = true :=
  row_decoded_column integerGrams directData pair0471 pair0920 920 pair_query0920.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0471 pair0920 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0471 pair0920 7 30 15 35 0 0 0 0 0 pair_query0471.permutations pair_query0920.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0471 pair0920 471 920 164 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0471 pair_query0920 holo_map164 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 15 35
    30 68 1 23 16 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0484 ordered_query2375 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0936 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 35 15 30 224 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0504 ordered_query1035 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 15 35 7 224 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2025 ordered_query2352 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 35 15 7 68 1 6 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2045 ordered_query1012 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0273 (by decide +kernel) )) scalar065_10)

theorem coefficient_0471_1110 :
    rowColumnCheck integerGrams directData pair0471 1110 = true :=
  row_decoded_column integerGrams directData pair0471 pair1110 1110 pair_query1110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0471 pair1110 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0471 pair1110 7 30 19 27 0 0 0 0 0 pair_query0471.permutations pair_query1110.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0471 pair1110 471 1110 164 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0471 pair_query1110 holo_map164 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    19 27 30 6 2 4 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0488 ordered_query1839 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 27 19 30 162 2 2 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0496 ordered_query1303 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 19 27 7 162 2 24 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2029 ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 27 19 7 6 2 24 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2037 ordered_query1280 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) )) scalar065_10)

theorem coefficient_0471_1156 :
    rowColumnCheck integerGrams directData pair0471 1156 = true :=
  row_decoded_column integerGrams directData pair0471 pair1156 1156 pair_query1156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0471 pair1156 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0471 pair1156 7 30 20 26 0 0 0 0 0 pair_query0471.permutations pair_query1156.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0471 pair1156 471 1156 164 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query0471 pair_query1156 holo_map164 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    20 26 30 130 2 2 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0489 ordered_query1772 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0077 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 26 20 30 38 2 4 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0495 ordered_query1370 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 20 26 7 38 2 24 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2030 ordered_query1749 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0685 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 30 26 20 7 130 2 24 11 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2036 ordered_query1347 mixed_map130
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0683 (by decide +kernel) )) scalar065_10)

theorem coefficient_0472_0165 :
    rowColumnCheck integerGrams directData pair0472 165 = true :=
  row_decoded_column integerGrams directData pair0472 pair0165 165 pair_query0165.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0472 pair0165 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0472 pair0165 7 31 2 34 0 0 0 0 0 pair_query0472.permutations pair_query0165.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0472 pair0165 472 165 172 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0472 pair_query0165 holo_map172 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 2
    34 31 12 2 19 13 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query0471 ordered_query2309 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 34 2 31 160 2 2 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0503 ordered_query0165 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 2 34 7 160 2 19 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2079 ordered_query2285
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0543 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 34 2 7 12 2 4 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2111 ordered_query0141 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0472_0290 :
    rowColumnCheck integerGrams directData pair0472 290 = true :=
  row_decoded_column integerGrams directData pair0472 pair0290 290 pair_query0290.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0472 pair0290 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0472 pair0290 7 31 4 32 0 0 0 0 0 pair_query0472.permutations pair_query0290.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0472 pair0290 472 290 172 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0472 pair_query0290 holo_map172 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4
    32 31 128 1 11 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query2175 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0466 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 32 4 31 44 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query0501 ordered_query0299 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 4 32 7 44 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2081 ordered_query2151 mixed_map044 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 32 4 7 128 1 36 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2109 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1441 (by decide +kernel) )) scalar065_10)

theorem coefficient_0472_0353 :
    rowColumnCheck integerGrams directData pair0472 353 = true :=
  row_decoded_column integerGrams directData pair0472 pair0353 353 pair_query0353.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0472 pair0353 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0472
    pair0353 7 31 5 33 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0472.permutations pair_query0353.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0472 pair0353 472 353 172 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0472 pair_query0353
    holo_map172 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 33 31 136 1 31 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query0474 ordered_query2242 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    33 5 31 36 2 4 2 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0502 ordered_query0366 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 5 33 7 36 2 11 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2082 ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0321 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 31 33 5 7 136 1 26 21 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2110 ordered_query0342 mixed_map136 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1061 (by decide +kernel) )) scalar036_01)

theorem coefficient_0472_0411 :
    rowColumnCheck integerGrams directData pair0472 411 = true :=
  row_decoded_column integerGrams directData pair0472 pair0411 411 pair_query0411.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0472 pair0411 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0472 pair0411 7 31 6 30 0 0 0 0 0 pair_query0472.permutations pair_query0411.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0472 pair0411 472 411 172 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0472 pair_query0411 holo_map172 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6
    30 31 8 1 31 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query0475 ordered_query2041 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1246 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 7 30 6 31 164 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0499 ordered_query0433 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0039
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 6 30 7 164 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2083 ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 30 6 7 8 1 16 21 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2107 ordered_query0409 mixed_map008
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0661 (by decide +kernel) )) scalar065_10)

theorem coefficient_0472_0472 :
    rowColumnCheck integerGrams directData pair0472 472 = true :=
  row_decoded_column integerGrams directData pair0472 pair0472 472 pair_query0472.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0472 pair0472 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0472
    pair0472 7 31 7 31 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0472.permutations pair_query0472.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0472 pair0472 472 472 172 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0472 pair_query0472 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 31 31 0 0 7 31 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query0476 ordered_query2108 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0500 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 31 7
    31 172 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0500 ordered_query0500 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 7 31 7 172 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2084
    ordered_query2084 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 31 7 7 0 0 31 7 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2108 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2084 (by decide +kernel) )) scalar056_13)

theorem coefficient_0472_0651 :
    rowColumnCheck integerGrams directData pair0472 651 = true :=
  row_decoded_column integerGrams directData pair0472 pair0651 651 pair_query0651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0472 pair0651 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0472
    pair0651 7 31 10 36 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0472.permutations pair_query0651.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0472 pair0651 472 651 172 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0472 pair_query0651 holo_map172
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 10 36 31 72 2 27 13 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0479 ordered_query2443 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 36 10 31 228 3 5 3 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0505 ordered_query0701 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0093
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 10 36 7 228 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2087 ordered_query2419
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 36 10 7 72 2 4 22 28 1 (-1) (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2113 ordered_query0677 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0134 (by decide +kernel) )) scalar056_06)

theorem coefficient_0472_0868 :
    rowColumnCheck integerGrams directData pair0472 868 = true :=
  row_decoded_column integerGrams directData pair0472 pair0868 868 pair_query0868.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0472 pair0868 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0472 pair0868 7 31 14 35 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0472.permutations
    pair_query0868.permutations (row_hnum_of_cached_queries integerGrams directData pair0472 pair0868 472 868 172 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0472
    pair_query0868 holo_map172 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 14 35 31 76 2 23 13 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0483 ordered_query2376 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    35 14 31 224 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0504 ordered_query0969 mixed_map224 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 14 35 7 224 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2091 ordered_query2352 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31
    35 14 7 76 2 4 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2112 ordered_query0945 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0138 (by decide +kernel) )) scalar056_02)

theorem coefficient_0472_1062 :
    rowColumnCheck integerGrams directData pair0472 1062 = true :=
  row_decoded_column integerGrams directData pair0472 pair1062 1062 pair_query1062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0472 pair1062 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0472 pair1062 7 31 18 27 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query0472.permutations
    pair_query1062.permutations (row_hnum_of_cached_queries integerGrams directData pair0472 pair1062 472 1062 172 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0472
    pair_query1062 holo_map172 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 18 27 31 14 3 4 15 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query0487 ordered_query1840 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    27 18 31 162 2 2 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query0496 ordered_query1237 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 18 27 7 162 2 27 11 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2095
    ordered_query1816 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 27 18 7 14 3 16 9 18 1 1
    (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2104 ordered_query1213 mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297
    (by decide +kernel) )) scalar056_01)

theorem coefficient_0472_1155 :
    rowColumnCheck integerGrams directData pair0472 1155 = true :=
  row_decoded_column integerGrams directData pair0472 pair1155 1155 pair_query1155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0472 pair1155 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0472
    pair1155 7 31 20 25 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0472.permutations pair_query1155.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0472 pair1155 472 1155 172 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0472 pair_query1155
    holo_map172 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 25 31 130 2 2 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query0489 ordered_query1706 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    25 20 31 46 3 4 15 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0494 ordered_query1371 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 20 25 7 46 3 16 9 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2097
    ordered_query1682 mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 31 25 20 7 130 2 27 11 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2102 ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0767
    (by decide +kernel) )) scalar056_06)

theorem coefficient_0473_0100 :
    rowColumnCheck integerGrams directData pair0473 100 = true :=
  row_decoded_column integerGrams directData pair0473 pair0100 100 pair_query0100.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0473 pair0100 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0473 pair0100 7 32 1 34 0 0 0 0 0 pair_query0473.permutations pair_query0100.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0473 pair0100 473 100 44 3 4 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0473 pair_query0100 holo_map044 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 1 34
    32 140 2 19 13 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query0470 ordered_query2310 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0545 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 34 1 32 160 2 2 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query0503 ordered_query0099 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 1 34 7 160 2 18 11 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2145 ordered_query2285
    First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0515 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 34 1 7 140 2 4 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2178 ordered_query0074 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0120 (by decide +kernel) )) scalar065_10)

theorem coefficient_0473_0289 :
    rowColumnCheck integerGrams directData pair0473 289 = true :=
  row_decoded_column integerGrams directData pair0473 pair0289 289 pair_query0289.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0473 pair0289 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0473 pair0289 7 32 4 31 0 0 0 0 0 pair_query0473.permutations pair_query0289.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0473 pair0289 473 289 44 3 4 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0473 pair_query0289 holo_map044 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 4 31
    32 128 1 11 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query0473 ordered_query2109 mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0476 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 31 4 32 172 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query0500 ordered_query0300 mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 4 31 7 172 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2148 ordered_query2084 mixed_map172 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 31 4 7 128 1 26 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2175 ordered_query0275 mixed_map128
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1041 (by decide +kernel) )) scalar065_10)

theorem coefficient_0473_0350 :
    rowColumnCheck integerGrams directData pair0473 350 = true :=
  row_decoded_column integerGrams directData pair0473 pair0350 350 pair_query0350.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0473 pair0350 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0473 pair0350 7 32 5 30 0 0 0 0 0 pair_query0473.permutations pair_query0350.permutations (row_hnum_of_cached_queries integerGrams directData
    pair0473 pair0350 473 350 44 3 4 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query0473 pair_query0350 holo_map044 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 5 30
    32 136 1 31 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query0474 ordered_query2042 mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 7 30 5 32 164 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query0499 ordered_query0367 mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 5 30 7 164 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2149 ordered_query2017 mixed_map164 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 30 5 7 136 1 16 21 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2174 ordered_query0342 mixed_map136
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0661 (by decide +kernel) )) scalar065_10)

theorem coefficient_0473_0414 :
    rowColumnCheck integerGrams directData pair0473 414 = true :=
  row_decoded_column integerGrams directData pair0473 pair0414 414 pair_query0414.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0473 pair0414 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0473
    pair0414 7 32 6 33 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query0473.permutations pair_query0414.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0473 pair0414 473 414 44 3 4 3 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query0473 pair_query0414 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 6 33 32 8 1 31 36 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query0475 ordered_query2243 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1276 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 33 6 32 36 2 4 3 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query0502 ordered_query0434 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 6 33 7 36 2 12 13 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2150
    ordered_query2218 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0349 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 33 6 7 8 1 26 21 40 1
    1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2177 ordered_query0409 mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1061
    (by decide +kernel) )) scalar036_01)

theorem coefficient_0473_0473 :
    rowColumnCheck integerGrams directData pair0473 473 = true :=
  row_decoded_column integerGrams directData pair0473 pair0473 473 pair_query0473.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0473 pair0473 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0473
    pair0473 7 32 7 32 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query0473.permutations pair_query0473.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0473 pair0473 473 473 44 3 4 4 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query0473 pair_query0473 holo_map044 holo_dim3
    holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 7 32 32 0 0 7 32 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query0476
    ordered_query2176 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_0501 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 32 7 32 44 3 4 4 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query0501 ordered_query0501 mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0076
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 7 32 7 44 3 9 9 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2151 ordered_query2151 mixed_map044
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 32 7 7 0 0 32 7 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2176 ordered_query0476 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2151 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_0473_0594 :
    rowColumnCheck integerGrams directData pair0473 594 = true :=
  row_decoded_column integerGrams directData pair0473 pair0594 594 pair_query0594.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0473 pair0594 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0473 pair0594 7 32 9 36 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0473.permutations
    pair_query0594.permutations (row_hnum_of_cached_queries integerGrams directData pair0473 pair0594 473 594 44 3 4 5 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0473
    pair_query0594 holo_map044 holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 9 36 32 200 2 27 13 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0478 ordered_query2444 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0769 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    36 9 32 228 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0505 ordered_query0635 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 9 36 7 228 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2153 ordered_query2419 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    36 9 7 200 2 4 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2180 ordered_query0610 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0134 (by decide +kernel) )) scalar056_02)

theorem coefficient_0473_0815 :
    rowColumnCheck integerGrams directData pair0473 815 = true :=
  row_decoded_column integerGrams directData pair0473 pair0815 815 pair_query0815.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0473 pair0815 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0473
    pair0815 7 32 13 35 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query0473.permutations pair_query0815.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0473 pair0815 473 815 44 3 4 6 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0473 pair_query0815 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 13 35 32 204 2 23 13 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query0482 ordered_query2377 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0657 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 35 13 32 224 3 6 4 18 (-1)
    (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query0504 ordered_query0903 mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 13 35 7 224 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2157 ordered_query2352
    mixed_map224 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 35 13 7 204 2 4 26 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2179 ordered_query0878 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0138 (by decide +kernel) )) scalar056_06)

theorem coefficient_0473_1013 :
    rowColumnCheck integerGrams directData pair0473 1013 = true :=
  row_decoded_column integerGrams directData pair0473 pair1013 1013 pair_query1013.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0473 pair1013 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair0473
    pair1013 7 32 17 27 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query0473.permutations pair_query1013.permutations
    (row_hnum_of_cached_queries integerGrams directData pair0473 pair1013 473 1013 44 3 4 8 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query0473 pair_query1013 holo_map044
    holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 17 27 32 142 3 4 15 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query0486 ordered_query1841 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 27 17 32 162 2 2 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query0496 ordered_query1171 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 17 27 7 162 2 26 11 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2161 ordered_query1816 mixed_map162
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0739 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 27 17 7 142 3 16 9 18 1 (-1) (-23290947369021169875057275970)
    23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2171 ordered_query1146 mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) )) scalar056_05)

theorem coefficient_0473_1154 :
    rowColumnCheck integerGrams directData pair0473 1154 = true :=
  row_decoded_column integerGrams directData pair0473 pair1154 1154 pair_query1154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0473 pair1154 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0473 pair1154 7 32 20 24 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query0473.permutations
    pair_query1154.permutations (row_hnum_of_cached_queries integerGrams directData pair0473 pair1154 473 1154 44 3 4 7 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query0473
    pair_query1154 holo_map044 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 20 24 32 130 2 2 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query0489 ordered_query1640 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    24 20 32 174 3 4 15 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query0493 ordered_query1372 mixed_map174 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32 20 24 7 174 3 16 9 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2164 ordered_query1615 mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0297 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 32
    24 20 7 130 2 26 11 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2168 ordered_query1347 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0739 (by decide +kernel) )) scalar056_02)

theorem coefficient_0474_0034 :
    rowColumnCheck integerGrams directData pair0474 34 = true :=
  row_decoded_column integerGrams directData pair0474 pair0034 34 pair_query0034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair0474 pair0034 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair0474 pair0034 7 33 0 34 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query0474.permutations
    pair_query0034.permutations (row_hnum_of_cached_queries integerGrams directData pair0474 pair0034 474 34 36 2 4 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query0474
    pair_query0034 holo_map036 holo_dim2 holo_nums2 entry_holo2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7 0 34 33 132 2 17 13 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query0469 ordered_query2311 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0489 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 7
    34 0 33 160 2 2 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query0503 ordered_query0033 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 33 0 34 7 160 2 17 11 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2211 ordered_query2285 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0487 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 33 34 0 7 132 2 4 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2245 ordered_query0007 mixed_map132 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0112 (by decide +kernel) )) scalar063_04)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
