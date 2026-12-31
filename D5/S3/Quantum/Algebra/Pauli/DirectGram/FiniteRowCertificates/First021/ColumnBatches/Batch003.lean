/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch003.coefficient_1210_2175
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1210_2175 :
    rowColumnCheck integerGrams directData pair1210 2175 = true :=
  row_decoded_column integerGrams directData pair1210 pair2175 2175 pair_query2175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair2175 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1210 pair2175 21 34 53 55 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1210.permutations
    pair_query2175.permutations (row_hnum_of_cached_queries integerGrams directData pair1210 pair2175 1210 2175 98 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1210
    pair_query2175 holo_map098 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 53 55 34 23 3 3 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1460 ordered_query3719 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    55 53 34 117 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1462 ordered_query3585 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 53 55 21 117 3 3 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2331 ordered_query3706 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 34 55 53 21 23 3 6 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2333 ordered_query3572 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_1210_2270 :
    rowColumnCheck integerGrams directData pair1210 2270 = true :=
  row_decoded_column integerGrams directData pair1210 pair2270 2270 pair_query2270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair2270 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1210 pair2270 21 34 63 65 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1210.permutations
    pair_query2270.permutations (row_hnum_of_cached_queries integerGrams directData pair1210 pair2270 1210 2270 98 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1210
    pair_query2270 holo_map098 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 63 65 34 22 3 3 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1470 ordered_query4389 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 65 63 34 116 3 6 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1472 ordered_query4255 First066Data.first066_mixed_map116
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 34 63 65 21 116 3 3 12 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2341 ordered_query4376 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 34 65 63 21 22 3 6 10 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2343 ordered_query4242
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_02)

theorem coefficient_1211_0023 :
    rowColumnCheck integerGrams directData pair1211 23 = true :=
  row_decoded_column integerGrams directData pair1211 pair0023 23 pair_query0023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0023 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1211 pair0023 21 35 0 23 0 0 0 0 0 pair_query1211.permutations pair_query0023.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1211 pair0023 1211 23 34 1 15 0 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0023 holo_map034 holo_dim1 holo_nums1 entry_holo1_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    0 23 35 70 2 17 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1407 ordered_query1576 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 23 0 35 100 2 25 0 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1430 ordered_query0035 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 0 23 21 100 2 17 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2345 ordered_query1562
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0496 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 23 0 21 70 2 25 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2368 ordered_query0021 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0700 (by decide +kernel) )) scalar065_10)

theorem coefficient_1211_0090 :
    rowColumnCheck integerGrams directData pair1211 90 = true :=
  row_decoded_column integerGrams directData pair1211 pair0090 90 pair_query0090.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0090 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1211 pair0090 21 35 1 24 0 0 0 0 0 pair_query1211.permutations pair_query0090.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1211 pair0090 1211 90 34 1 15 1 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0090 holo_map034 holo_dim1 holo_nums1 entry_holo1_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    1 24 35 78 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1408 ordered_query1643 mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 24 1 35 108 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1431 ordered_query0102 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 1 24 21 108 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2346 ordered_query1629 mixed_map108 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 24 1 21 78 3 17 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2369 ordered_query0088 mixed_map078
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1211_0156 :
    rowColumnCheck integerGrams directData pair1211 156 = true :=
  row_decoded_column integerGrams directData pair1211 pair0156 156 pair_query0156.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0156 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1211 pair0156 21 35 2 25 0 0 0 0 0 pair_query1211.permutations pair_query0156.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1211 pair0156 1211 156 34 1 15 2 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0156 holo_map034 holo_dim1 holo_nums1 entry_holo1_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    2 25 35 206 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1409 ordered_query1710 mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 25 2 35 236 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1432 ordered_query0169 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 2 25 21 236 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2347 ordered_query1696 mixed_map236 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 25 2 21 206 3 17 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2370 ordered_query0155 mixed_map206
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1211_0221 :
    rowColumnCheck integerGrams directData pair1211 221 = true :=
  row_decoded_column integerGrams directData pair1211 pair0221 221 pair_query0221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0221 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1211 pair0221 21 35 3 26 0 0 0 0 0 pair_query1211.permutations pair_query0221.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1211 pair0221 1211 221 34 1 15 3 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0221 holo_map034 holo_dim1 holo_nums1 entry_holo1_0303 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    3 26 35 198 3 11 14 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1410 ordered_query1777 mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 26 3 35 228 3 17 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1433 ordered_query0236 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 3 26 21 228 3 11 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2348 ordered_query1763 mixed_map228 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0212 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 26 3 21 198 3 17 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2371 ordered_query0222 mixed_map198
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0306 (by decide +kernel) )) scalar065_10)

theorem coefficient_1211_0285 :
    rowColumnCheck integerGrams directData pair1211 285 = true :=
  row_decoded_column integerGrams directData pair1211 pair0285 285 pair_query0285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0285 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1211 pair0285 21 35 4 27 0 0 0 0 0 pair_query1211.permutations pair_query0285.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1211 pair0285 1211 285 34 1 15 4 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0285 holo_map034 holo_dim1 holo_nums1 entry_holo1_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    4 27 35 66 2 18 23 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1411 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 27 4 35 96 2 26 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1434 ordered_query0303 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 27 21 96 2 18 23 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2349 ordered_query1830
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 27 4 21 66 2 26 9 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2372 ordered_query0289 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_1211_0528 :
    rowColumnCheck integerGrams directData pair1211 528 = true :=
  row_decoded_column integerGrams directData pair1211 pair0528 528 pair_query0528.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0528 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1211 pair0528 21 35 8 28 0 0 0 0 0 pair_query1211.permutations pair_query0528.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1211 pair0528 1211 528 34 1 15 5 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0528 holo_map034 holo_dim1 holo_nums1 entry_holo1_0305 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    8 28 35 2 1 15 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1415 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0625 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 28 8 35 32 1 35 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1435 ordered_query0571 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1405 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 28 21 32 1 15 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2353 ordered_query1897
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0625 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 28 8 21 2 1 35 5 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2373 ordered_query0557 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1405 (by decide +kernel) )) scalar065_10)

theorem coefficient_1211_0755 :
    rowColumnCheck integerGrams directData pair1211 755 = true :=
  row_decoded_column integerGrams directData pair1211 pair0755 755 pair_query0755.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0755 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1211 pair0755 21 35 12 29 0 0 0 0 0 pair_query1211.permutations pair_query0755.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1211 pair0755 1211 755 34 1 15 6 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0755 holo_map034 holo_dim1 holo_nums1 entry_holo1_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    12 29 35 6 2 18 23 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1419 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 29 12 35 36 2 26 9 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1436 ordered_query0839 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 12 29 21 36 2 18 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2357 ordered_query1964
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 12 21 6 2 26 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2374 ordered_query0825 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0737 (by decide +kernel) )) scalar065_10)

theorem coefficient_1211_0966 :
    rowColumnCheck integerGrams directData pair1211 966 = true :=
  row_decoded_column integerGrams directData pair1211 pair0966 966 pair_query0966.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0966 23865452385123749400000000000 0 4 ((-9684843301992766831156323090) +
    ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1211 pair0966 21 35 16 30 (-9684843301992766831156323090) (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180) pair_query1211.permutations
    pair_query0966.permutations (row_hnum_of_cached_queries integerGrams directData pair1211 pair0966 1211 966 34 1 15 10 20 (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090) _ _ IntegerQuarticData.holo1
    pair_query1211 pair_query0966 holo_map034 holo_dim1 holo_nums1 entry_holo1_0310 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 30 35 68 1 14 6 40 1 1 (-4745051516127706068852747180)
    (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query1423 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0566 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 30 16 35 102 2 21 20 28 (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query1437 ordered_query1107 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0608 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 16 30 21 102 2 25 24 28 (-1) (-1) (-38143431603123409315569091275)
    (-38143431603123409315569091275) IntegerQuarticData.mixed2 ordered_query2361 ordered_query2031 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0724 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 30 16 21 68 1 16 4 40 1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1 ordered_query2375 ordered_query1093 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0644 (by decide +kernel) )) scalar065_11)

theorem coefficient_1211_1017 :
    rowColumnCheck integerGrams directData pair1211 1017 = true :=
  row_decoded_column integerGrams directData pair1211 pair1017 1017 pair_query1017.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1017 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1211 pair1017 21 35 17 31 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1211.permutations
    pair_query1017.permutations (row_hnum_of_cached_queries integerGrams directData pair1211 pair1017 1211 1017 34 1 15 11 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1211 pair_query1017 holo_map034 holo_dim1 holo_nums1 entry_holo1_0311 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 31 35 76 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1424 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 31 17 35 110 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1438 ordered_query1174 mixed_map110
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 17 31 21 110 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2362 ordered_query2098 mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 31 17 21 76 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2376 ordered_query1160 mixed_map076
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1211_1067 :
    rowColumnCheck integerGrams directData pair1211 1067 = true :=
  row_decoded_column integerGrams directData pair1211 pair1067 1067 pair_query1067.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1067 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1211 pair1067 21 35 18 32 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1211.permutations
    pair_query1067.permutations (row_hnum_of_cached_queries integerGrams directData pair1211 pair1067 1211 1067 34 1 15 12 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1211 pair_query1067 holo_map034 holo_dim1 holo_nums1 entry_holo1_0312 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 32 35 204 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1425 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 32 18 35 238 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1439 ordered_query1241 mixed_map238
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 18 32 21 238 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2363 ordered_query2165 mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 32 18 21 204 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2377 ordered_query1227 mixed_map204
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1211_1116 :
    rowColumnCheck integerGrams directData pair1211 1116 = true :=
  row_decoded_column integerGrams directData pair1211 pair1116 1116 pair_query1116.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1116 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1211 pair1116 21 35 19 33 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1211.permutations
    pair_query1116.permutations (row_hnum_of_cached_queries integerGrams directData pair1211 pair1116 1211 1116 34 1 15 13 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1211 pair_query1116 holo_map034 holo_dim1 holo_nums1 entry_holo1_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 33 35 196 2 11 4 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1426 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0312 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 33 19 35 230 3 15 14 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1440 ordered_query1308 mixed_map230
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0284 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 19 33 21 230 3 17 16 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2364 ordered_query2232 mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0322 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 33 19 21 196 2 13 2 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2378 ordered_query1294 mixed_map196
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0366 (by decide +kernel) )) scalar065_12)

theorem coefficient_1211_1164 :
    rowColumnCheck integerGrams directData pair1211 1164 = true :=
  row_decoded_column integerGrams directData pair1211 pair1164 1164 pair_query1164.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1164 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1211 pair1164 21 35 20 34 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1211.permutations
    pair_query1164.permutations (row_hnum_of_cached_queries integerGrams directData pair1211 pair1164 1211 1164 34 1 15 14 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1211
    pair_query1164 holo_map034 holo_dim1 holo_nums1 entry_holo1_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 34 35 64 1 24 36 40 (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1427 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0996 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    34 20 35 98 2 22 23 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1441 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 34 21 98 2 26 27 28 1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query2365
    ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 20 21 64 1 26 34 40 (-1) (-1)
    22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2379 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1074
    (by decide +kernel) )) scalar065_13)

theorem coefficient_1211_1211 :
    rowColumnCheck integerGrams directData pair1211 1211 = true :=
  row_decoded_column integerGrams directData pair1211 pair1211 1211 pair_query1211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1211 23865452385123749400000000000 16 4 (81352034486840457608465657460 +
    (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1211
    pair1211 21 35 21 35 81352034486840457608465657460 21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190 pair_query1211.permutations pair_query1211.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1211 pair1211 1211 1211 34 1 15 15 20 (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460 _ _ IntegerQuarticData.holo1 pair_query1211 pair_query1211 holo_map034
    holo_dim1 holo_nums1 entry_holo1_0315 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 35 35 0 0 21 35 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1442 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 35
    21 35 34 1 25 25 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1 ordered_query1442 ordered_query1442 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 35 21 34 1 35 35 40 (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080
    IntegerQuarticData.mixed1 ordered_query2366 ordered_query2366 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 35 21 21 0 0 35 21 67 1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0 ordered_query2380 ordered_query1428 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2366 (by decide +kernel) )) scalar065_14)

theorem coefficient_1211_1257 :
    rowColumnCheck integerGrams directData pair1211 1257 = true :=
  row_decoded_column integerGrams directData pair1211 pair1257 1257 pair_query1257.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1257 23865452385123749400000000000 0 (-4) (75804034982608113227010054090 +
    (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1211 pair1257 21 35 22 36 75804034982608113227010054090 22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895 pair_query1211.permutations
    pair_query1257.permutations (row_hnum_of_cached_queries integerGrams directData pair1211 pair1257 1211 1257 34 1 15 16 20 (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090 _ _ IntegerQuarticData.holo1 pair_query1211
    pair_query1257 holo_map034 holo_dim1 holo_nums1 entry_holo1_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 36 35 4 1 24 36 40 1 1 22449492619752578117457614895 22449492619752578117457614895
    IntegerQuarticData.mixed1 ordered_query1429 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0996 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    36 22 35 38 2 22 23 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2 ordered_query1443 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0639 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 36 21 38 2 26 27 28 (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940)
    IntegerQuarticData.mixed2 ordered_query2367 ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0755 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    36 22 21 4 1 26 34 40 1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1 ordered_query2381 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1074 (by decide +kernel) )) scalar065_13)

theorem coefficient_1211_1821 :
    rowColumnCheck integerGrams directData pair1211 1821 = true :=
  row_decoded_column integerGrams directData pair1211 pair1821 1821 pair_query1821.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1821 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1211 pair1821 21 35 37 45 0 0 0 0 0 pair_query1211.permutations pair_query1821.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1211 pair1821 1211 1821 34 1 15 7 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1211 pair_query1821 holo_map034 holo_dim1 holo_nums1 entry_holo1_0307 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 37 45 35 71 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1444 ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 45 37 35 101 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1452 ordered_query2514 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 37 45 21 101 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2382 ordered_query3036
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 45 37 21 71 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2390 ordered_query2500 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1211_2004 :
    rowColumnCheck integerGrams directData pair1211 2004 = true :=
  row_decoded_column integerGrams directData pair1211 pair2004 2004 pair_query2004.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair2004 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1211 pair2004 21 35 44 46 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1211.permutations
    pair_query2004.permutations (row_hnum_of_cached_queries integerGrams directData pair1211 pair2004 1211 2004 34 1 15 17 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1211 pair_query2004 holo_map034 holo_dim1 holo_nums1 entry_holo1_0317 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44 46 35 69 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1451 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 46 44 35 103 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1453 ordered_query2983 mixed_map103
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 44 46 21 103 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2389 ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 46 44 21 69 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2391 ordered_query2969 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1211_2076 :
    rowColumnCheck integerGrams directData pair1211 2076 = true :=
  row_decoded_column integerGrams directData pair1211 pair2076 2076 pair_query2076.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair2076 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1211 pair2076 21 35 47 55 0 0 0 0 0 pair_query1211.permutations pair_query2076.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1211 pair2076 1211 2076 34 1 15 8 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1211 pair_query2076 holo_map034 holo_dim1 holo_nums1 entry_holo1_0308 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 47 55 35 87 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1454 ordered_query3720 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 55 47 35 117 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1462 ordered_query3184 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 47 55 21 117 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2392 ordered_query3706
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 55 47 21 87 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2400 ordered_query3170 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1211_2189 :
    rowColumnCheck integerGrams directData pair1211 2189 = true :=
  row_decoded_column integerGrams directData pair1211 pair2189 2189 pair_query2189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair2189 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1211 pair2189 21 35 54 56 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1211.permutations
    pair_query2189.permutations (row_hnum_of_cached_queries integerGrams directData pair1211 pair2189 1211 2189 34 1 15 18 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1211 pair_query2189 holo_map034 holo_dim1 holo_nums1 entry_holo1_0318 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54 56 35 85 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1461 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 56 54 35 119 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1463 ordered_query3653 mixed_map119
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 54 56 21 119 3 6 13 18 (-1) (-1) (-23712106366495503676889808639)
    (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2399 ordered_query3773 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0121 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 56 54 21 85 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2401 ordered_query3639 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1211_2231 :
    rowColumnCheck integerGrams directData pair1211 2231 = true :=
  row_decoded_column integerGrams directData pair1211 pair2231 2231 pair_query2231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair2231 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1211 pair2231 21 35 57 65 0 0 0 0 0 pair_query1211.permutations pair_query2231.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1211 pair2231 1211 2231 34 1 15 9 20 (-1) 1 0 0 _ _ IntegerQuarticData.holo1 pair_query1211 pair_query2231 holo_map034 holo_dim1 holo_nums1 entry_holo1_0309 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    21 57 65 35 86 3 2 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1464 ordered_query4390 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 65 57 35 116 3 6 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1472 ordered_query3854 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 57 65 21 116 3 2 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2402 ordered_query4376
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 65 57 21 86 3 6 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query2410 ordered_query3840 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0115 (by decide +kernel) )) scalar065_10)

theorem coefficient_1211_2274 :
    rowColumnCheck integerGrams directData pair1211 2274 = true :=
  row_decoded_column integerGrams directData pair1211 pair2274 2274 pair_query2274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair2274 23865452385123749400000000000 0 4 ((-33059566747044684903782451726) +
    ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1211 pair2274 21 35 64 66 (-33059566747044684903782451726) (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498) pair_query1211.permutations
    pair_query2274.permutations (row_hnum_of_cached_queries integerGrams directData pair1211 pair2274 1211 2274 34 1 15 19 20 (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726) _ _ IntegerQuarticData.holo1
    pair_query1211 pair_query2274 holo_map034 holo_dim1 holo_nums1 entry_holo1_0319 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 64 66 35 84 2 5 16 28 1 1 (-7489015030229652671218965498)
    (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query1471 ordered_query4457 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0156 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 66 64 35 118 3 5 12 18 (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query1473 ordered_query4323
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 64 66 21 118 3 6 13 18 (-1) (-1)
    (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3 ordered_query2409 ordered_query4443 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0121 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 66 64 21 84 2 7 14 28 1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2 ordered_query2411
    ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0210 (by decide +kernel) )) scalar065_12)

theorem coefficient_1212_0027 :
    rowColumnCheck integerGrams directData pair1212 27 = true :=
  row_decoded_column integerGrams directData pair1212 pair0027 27 pair_query0027.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0027 23865452385123749400000000000 0 4 ((-43959003320686355992444273920) +
    ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1212 pair0027 21 36 0 27 (-43959003320686355992444273920) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) pair_query1212.permutations
    pair_query0027.permutations (row_hnum_of_cached_queries integerGrams directData pair1212 pair0027 1212 27 38 2 12 0 14 (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920) _ _ IntegerQuarticData.holo2 pair_query1212
    pair_query0027 holo_map038 holo_dim2 holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 0 27 36 70 2 17 22 28 1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query1407 ordered_query1845 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0498 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    27 0 36 96 2 26 0 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query1434 ordered_query0036 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0728 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 0 27 21 96 2 17 23 28 1 1 (-12875701554952160401888931520) (-12875701554952160401888931520)
    IntegerQuarticData.mixed2 ordered_query2412 ordered_query1830 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0499 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 27 0 21 70 2 27 0 28 (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2 ordered_query2439 ordered_query0021 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0756 (by decide +kernel) )) scalar056_10)

theorem coefficient_1212_0281 :
    rowColumnCheck integerGrams directData pair1212 281 = true :=
  row_decoded_column integerGrams directData pair1212 pair0281 281 pair_query0281.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0281 23865452385123749400000000000 0 (-4) ((-48757056057902854962638029692)
    + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1212
    pair0281 21 36 4 23 (-48757056057902854962638029692) 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 pair_query1212.permutations pair_query0281.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1212 pair0281 1212 281 38 2 12 1 14 (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692) _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0281 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 4 23 36 66 2 18 20 28 (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
    ordered_query1411 ordered_query1577 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0524 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 23 4 36 100 2 25 8 28
    (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query1430 ordered_query0304 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0708 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 4 23 21 100 2 19 20 28 (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2416
    ordered_query1562 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0552 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 23 4 21 66 2 25 9 28
    1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2 ordered_query2435 ordered_query0289 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0709
    (by decide +kernel) )) scalar056_00)

theorem coefficient_1212_0344 :
    rowColumnCheck integerGrams directData pair1212 344 = true :=
  row_decoded_column integerGrams directData pair1212 pair0344 344 pair_query0344.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0344 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1212
    pair0344 21 36 5 24 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1212.permutations pair_query0344.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1212 pair0344 1212 344 38 2 12 2 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0344 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 5 24 36 74 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1412 ordered_query1644 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 24 5 36 108 3 17 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1431 ordered_query0371 mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 5 24 21 108 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2417 ordered_query1629
    mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 24 5 21 74 3 17 6 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2436 ordered_query0356 mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_01)

theorem coefficient_1212_0406 :
    rowColumnCheck integerGrams directData pair1212 406 = true :=
  row_decoded_column integerGrams directData pair1212 pair0406 406 pair_query0406.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0406 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1212
    pair0406 21 36 6 25 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1212.permutations pair_query0406.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1212 pair0406 1212 406 38 2 12 3 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0406 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 6 25 36 202 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1413 ordered_query1711 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 25 6 36 236 3 17 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1432 ordered_query0438 mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 6 25 21 236 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2418 ordered_query1696
    mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 25 6 21 202 3 17 6 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2437 ordered_query0423 mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_01)

theorem coefficient_1212_0467 :
    rowColumnCheck integerGrams directData pair1212 467 = true :=
  row_decoded_column integerGrams directData pair1212 pair0467 467 pair_query0467.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0467 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1212
    pair0467 21 36 7 26 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1212.permutations pair_query0467.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1212 pair0467 1212 467 38 2 12 4 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0467 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 7 26 36 194 3 12 14 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1414 ordered_query1778 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0230 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 26 7 36 228 3 17 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1433 ordered_query0505 mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0311
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 7 26 21 228 3 13 14 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2419 ordered_query1763
    mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0248 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 26 7 21 194 3 17 6 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2438 ordered_query0490 mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0312 (by decide +kernel) )) scalar063_01)

theorem coefficient_1212_0529 :
    rowColumnCheck integerGrams directData pair1212 529 = true :=
  row_decoded_column integerGrams directData pair1212 pair0529 529 pair_query0529.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0529 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1212 pair0529 21 36 8 29 0 0 0 0 0 pair_query1212.permutations pair_query0529.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1212 pair0529 1212 529 38 2 12 8 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0529 holo_map038 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    8 29 36 2 1 15 26 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1415 ordered_query1979 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0626 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 29 8 36 36 2 26 8 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1436 ordered_query0572 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0736 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 8 29 21 36 2 19 23 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2420 ordered_query1964
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0555 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 29 8 21 2 1 36 5 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query2441 ordered_query0557 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1445 (by decide +kernel) )) scalar065_10)

theorem coefficient_1212_0754 :
    rowColumnCheck integerGrams directData pair1212 754 = true :=
  row_decoded_column integerGrams directData pair1212 pair0754 754 pair_query0754.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0754 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1212 pair0754 21 36 12 28 0 0 0 0 0 pair_query1212.permutations pair_query0754.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1212 pair0754 1212 754 38 2 12 9 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0754 holo_map038 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    12 28 36 6 2 18 22 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1419 ordered_query1912 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0526 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 28 12 36 32 1 35 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1435 ordered_query0840 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 12 28 21 32 1 16 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2424 ordered_query1897
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0665 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 28 12 21 6 2 27 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query2440 ordered_query0825 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0765 (by decide +kernel) )) scalar065_10)

theorem coefficient_1212_0970 :
    rowColumnCheck integerGrams directData pair1212 970 = true :=
  row_decoded_column integerGrams directData pair1212 pair0970 970 pair_query0970.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0970 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1212 pair0970 21 36 16 34 0 0 0 0 0 pair_query1212.permutations pair_query0970.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1212 pair0970 1212 970 38 2 12 10 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0970 holo_map038 holo_dim2 holo_nums2 entry_holo2_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 21 16 34 36 68 1 14 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1423 ordered_query2314 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0586 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 34 16 36 98 2 22 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1441 ordered_query1108 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0636 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 16 34 21 98 2 25 27 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2428 ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0727 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 34 16 21 68 1 36 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2446 ordered_query1093 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1444 (by decide +kernel) )) scalar065_10)

theorem coefficient_1212_1160 :
    rowColumnCheck integerGrams directData pair1212 1160 = true :=
  row_decoded_column integerGrams directData pair1212 pair1160 1160 pair_query1160.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair1160 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1212 pair1160 21 36 20 30 0 0 0 0 0 pair_query1212.permutations pair_query1160.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1212 pair1160 1212 1160 38 2 12 11 14 (-1) (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1212 pair_query1160 holo_map038 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams
    directData 21 20 30 36 64 1 24 6 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1427 ordered_query2046 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0966 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 30 20 36 102 2 21 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1437 ordered_query1376 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 20 30 21 102 2 27 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2432 ordered_query2031 mixed_map102
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 30 20 21 64 1 16 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1
    ordered_query2442 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0674 (by decide +kernel) )) scalar065_10)

theorem coefficient_1212_1212 :
    rowColumnCheck integerGrams directData pair1212 1212 = true :=
  row_decoded_column integerGrams directData pair1212 pair1212 1212 pair_query1212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair1212 23865452385123749400000000000 16 4 (90672086112026664994692603660 +
    (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1212
    pair1212 21 36 21 36 90672086112026664994692603660 7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960 pair_query1212.permutations pair_query1212.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1212 pair1212 1212 1212 38 2 12 12 14 (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660 _ _ IntegerQuarticData.holo2 pair_query1212 pair_query1212 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 36 36 0 0 21 36 67 1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query2448 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1443 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 36
    21 36 38 2 22 22 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query1443 ordered_query1443 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0638 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 21 36 21 38 2 27 27 28 (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2 ordered_query2433
    ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0783 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 36 21 21 0 0 36 21 67 1 1
    7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0 ordered_query2448 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2433 (by decide +kernel) )) scalar056_15)

theorem coefficient_1212_1256 :
    rowColumnCheck integerGrams directData pair1212 1256 = true :=
  row_decoded_column integerGrams directData pair1212 pair1256 1256 pair_query1256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair1256 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1212 pair1256 21 36 22 35 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1212.permutations
    pair_query1256.permutations (row_hnum_of_cached_queries integerGrams directData pair1212 pair1256 1212 1256 38 2 12 13 14 (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2
    pair_query1212 pair_query1256 holo_map038 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 35 36 4 1 24 26 40 1 1 (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1429 ordered_query2381 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0986 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 35 22 36 34 1 25 26 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query1442 ordered_query1510
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 22 35 21 34 1 36 35 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2434 ordered_query2366 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_1475 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 35 22 21 4 1 36 34 40 1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2447
    ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1474 (by decide +kernel) )) scalar056_11)

theorem coefficient_1212_1931 :
    rowColumnCheck integerGrams directData pair1212 1931 = true :=
  row_decoded_column integerGrams directData pair1212 pair1931 1931 pair_query1931.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair1931 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1212
    pair1931 21 36 41 45 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1212.permutations pair_query1931.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1212 pair1931 1212 1931 38 2 12 5 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1212 pair_query1931 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 41 45 36 67 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1448 ordered_query3051 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 45 41 36 101 3 6 9 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1452 ordered_query2783 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 41 45 21 101 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2453
    ordered_query3036 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 45 41 21 67 3 6 10 18
    1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2457 ordered_query2768 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1212_2146 :
    rowColumnCheck integerGrams directData pair1212 2146 = true :=
  row_decoded_column integerGrams directData pair1212 pair2146 2146 pair_query2146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair2146 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1212
    pair2146 21 36 51 55 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1212.permutations pair_query2146.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1212 pair2146 1212 2146 38 2 12 6 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1212 pair_query2146 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 51 55 36 83 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1458 ordered_query3721 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 55 51 36 117 3 6 9 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1462 ordered_query3453 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 51 55 21 117 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2463
    ordered_query3706 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 55 51 21 83 3 6 10 18
    1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2467 ordered_query3438 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1212_2261 :
    rowColumnCheck integerGrams directData pair1212 2261 = true :=
  row_decoded_column integerGrams directData pair1212 pair2261 2261 pair_query2261.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair2261 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1212
    pair2261 21 36 61 65 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1212.permutations pair_query2261.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1212 pair2261 1212 2261 38 2 12 7 14 (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1212 pair_query2261 holo_map038
    holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 61 65 36 82 3 3 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1468 ordered_query4391 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 65
    61 36 116 3 6 9 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1472 ordered_query4123 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0117 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 36 61 65 21 116 3 4 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query2473 ordered_query4376 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0084 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 36 65 61 21 82 3 6 10 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2477 ordered_query4108 First066Data.first066_mixed_map082
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0118 (by decide +kernel) )) scalar063_01)

theorem coefficient_1213_0544 :
    rowColumnCheck integerGrams directData pair1213 544 = true :=
  row_decoded_column integerGrams directData pair1213 pair0544 544 pair_query0544.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair0544 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1213
    pair0544 21 37 8 44 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1213.permutations pair_query0544.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1213 pair0544 1213 544 71 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1213 pair_query0544 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 8 44 37 2 1 15 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1415 ordered_query2985 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0617 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44
    8 37 69 2 5 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1451 ordered_query0573 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 8 44 21 69 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2487 ordered_query2969 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 44 8 21 2 1 7 5 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2523 ordered_query0557 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0285 (by decide +kernel) ))
    scalar036_02)

theorem coefficient_1213_0978 :
    rowColumnCheck integerGrams directData pair1213 978 = true :=
  row_decoded_column integerGrams directData pair1213 pair0978 978 pair_query0978.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair0978 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1213
    pair0978 21 37 16 42 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1213.permutations pair_query0978.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1213 pair0978 1213 978 71 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1213 pair_query0978 holo_map071
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 42 37 68 1 14 17 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1423 ordered_query2851 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0577 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 42 16 37 3 2 6 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1449 ordered_query1109 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 16 42 21 3 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2495
    ordered_query2835 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 42 16 21 68 1 7 4 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query2521 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0284
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1213_1173 :
    rowColumnCheck integerGrams directData pair1213 1173 = true :=
  row_decoded_column integerGrams directData pair1213 pair1173 1173 pair_query1173.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair1173 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1213 pair1173 21 37 20 43 0 0 0 0 0 pair_query1213.permutations pair_query1173.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1213 pair1173 1213 1173 71 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1213 pair_query1173 holo_map071 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    20 43 37 64 1 24 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1427 ordered_query2918 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0977 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 43 20 37 7 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1450 ordered_query1377 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 20 43 21 7 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2499 ordered_query2902 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 43 20 21 64 1 7 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2522 ordered_query1361 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_1213_1213 :
    rowColumnCheck integerGrams directData pair1213 1213 = true :=
  row_decoded_column integerGrams directData pair1213 pair1213 1213 pair_query1213.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair1213 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1213 pair1213 21 37 21 37 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1213.permutations
    pair_query1213.permutations (row_hnum_of_cached_queries integerGrams directData pair1213 pair1213 1213 1213 71 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1213
    pair_query1213 holo_map071 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 37 37 0 0 21 37 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1428 ordered_query2516 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1444 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 37 21 37 71 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1444 ordered_query1444 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 21 37 21 71 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query2500 ordered_query2500 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37
    37 21 21 0 0 37 21 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query2516 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_2500 (by decide +kernel) )) scalar036_03)

theorem coefficient_1213_1262 :
    rowColumnCheck integerGrams directData pair1213 1262 = true :=
  row_decoded_column integerGrams directData pair1213 pair1262 1262 pair_query1262.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair1262 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1213 pair1262 21 37 22 41 0 0 0 0 0 pair_query1213.permutations pair_query1262.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1213 pair1262 1213 1262 71 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1213 pair_query1262 holo_map071 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    22 41 37 4 1 24 17 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1429 ordered_query2784 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0977 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 41 22 37 67 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1448 ordered_query1511 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 22 41 21 67 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2501 ordered_query2768 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 41 22 21 4 1 7 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2520 ordered_query1495 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0314 (by decide +kernel) )) scalar065_10)

theorem coefficient_1213_1516 :
    rowColumnCheck integerGrams directData pair1213 1516 = true :=
  row_decoded_column integerGrams directData pair1213 pair1516 1516 pair_query1516.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair1516 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1213 pair1516 21 37 28 46 0 0 0 0 0 pair_query1213.permutations pair_query1516.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1213 pair1516 1213 1516 71 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1213 pair_query1516 holo_map071 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 28
    46 37 32 1 35 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1435 ordered_query3119 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1417 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 46 28 37 103 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1453 ordered_query1913 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 28 46 21 103 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2507 ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 46 28 21 32 1 7 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2525 ordered_query1897
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0305 (by decide +kernel) )) scalar065_10)

theorem coefficient_1213_1760 :
    rowColumnCheck integerGrams directData pair1213 1760 = true :=
  row_decoded_column integerGrams directData pair1213 pair1760 1760 pair_query1760.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair1760 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1213 pair1760 21 37 35 45 0 0 0 0 0 pair_query1213.permutations pair_query1760.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1213 pair1760 1213 1760 71 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1213 pair_query1760 holo_map071 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 35
    45 37 34 1 25 17 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1442 ordered_query3052 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1017 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 45 35 37 101 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1452 ordered_query2382 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 35 45 21 101 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2514 ordered_query3036
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 45 35 21 34 1 7 35 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query2524 ordered_query2366 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0315 (by decide +kernel) )) scalar065_10)

theorem coefficient_1213_2170 :
    rowColumnCheck integerGrams directData pair1213 2170 = true :=
  row_decoded_column integerGrams directData pair1213 pair2170 2170 pair_query2170.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair2170 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1213 pair2170 21 37 52 64 0 0 0 0 0 pair_query1213.permutations pair_query2170.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1213 pair2170 1213 2170 71 3 2 7 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1213 pair_query2170 holo_map071 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 52
    64 37 19 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1459 ordered_query4325 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 64 52 37 84 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1471 ordered_query3521 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 52 64 21 84 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2531 ordered_query4309
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 64 52 21 19 2 20 15 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2543 ordered_query3505 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )) scalar065_10)

theorem coefficient_1213_2195 :
    rowColumnCheck integerGrams directData pair1213 2195 = true :=
  row_decoded_column integerGrams directData pair1213 pair2195 2195 pair_query2195.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair2195 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1213 pair2195 21 37 54 62 0 0 0 0 0 pair_query1213.permutations pair_query2195.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1213 pair2195 1213 2195 71 3 2 8 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1213 pair_query2195 holo_map071 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54
    62 37 85 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1461 ordered_query4191 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 62 54 37 18 2 6 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1469 ordered_query3655 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 54 62 21 18 2 24 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2533 ordered_query4175
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0687 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 37 62 54 21 85 2 20 14 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2541 ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )) scalar065_10)

theorem coefficient_1214_0602 :
    rowColumnCheck integerGrams directData pair1214 602 = true :=
  row_decoded_column integerGrams directData pair1214 pair0602 602 pair_query0602.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1214 pair0602 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1214
    pair0602 21 38 9 44 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1214.permutations pair_query0602.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1214 pair0602 1214 602 79 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1214 pair_query0602 holo_map079
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 9 44 38 10 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1416 ordered_query2986 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44 9 38 69 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1451 ordered_query0641 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 9 44 21 69 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2555 ordered_query2969 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 44 9 21 10 2 5 3 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2590 ordered_query0624 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143 (by decide +kernel) )) scalar036_00)

theorem coefficient_1214_1028 :
    rowColumnCheck integerGrams directData pair1214 1028 = true :=
  row_decoded_column integerGrams directData pair1214 pair1028 1028 pair_query1028.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1214 pair1028 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1214
    pair1028 21 38 17 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1214.permutations pair_query1028.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1214 pair1028 1214 1028 79 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1214 pair_query1028 holo_map079
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 42 38 76 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1424 ordered_query2852 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 42 17 38 3 2 6 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1449 ordered_query1177 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 17 42 21 3 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2563
    ordered_query2835 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 42 17 21 76 2 5 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2588 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1214_1214 :
    rowColumnCheck integerGrams directData pair1214 1214 = true :=
  row_decoded_column integerGrams directData pair1214 pair1214 1214 pair_query1214.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1214 pair1214 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1214
    pair1214 21 38 21 38 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1214.permutations pair_query1214.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1214 pair1214 1214 1214 79 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1214 pair_query1214 holo_map079
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 38 38 0 0 21 38 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query2584 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1445 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 38
    21 38 79 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1445 ordered_query1445 mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 21 38 21 79 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2567
    ordered_query2567 mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 38 38 21 21 0 0 38 21 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2584 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2567 (by decide +kernel) )) scalar036_04)

theorem coefficient_1215_0659 :
    rowColumnCheck integerGrams directData pair1215 659 = true :=
  row_decoded_column integerGrams directData pair1215 pair0659 659 pair_query0659.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1215 pair0659 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1215
    pair0659 21 39 10 44 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1215.permutations pair_query0659.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1215 pair0659 1215 659 207 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1215 pair_query0659 holo_map207
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 10 44 39 138 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1417 ordered_query2987 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44 10 39 69 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1451 ordered_query0709 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 10 44 21 69 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2623 ordered_query2969 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 44 10 21 138 2 5 3 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2657 ordered_query0691 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143 (by decide +kernel) )) scalar036_00)

theorem coefficient_1215_1077 :
    rowColumnCheck integerGrams directData pair1215 1077 = true :=
  row_decoded_column integerGrams directData pair1215 pair1077 1077 pair_query1077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1215 pair1077 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1215
    pair1077 21 39 18 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1215.permutations pair_query1077.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1215 pair1077 1215 1077 207 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1215 pair_query1077 holo_map207
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 42 39 204 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1425 ordered_query2853 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 42 18 39 3 2 6 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1449 ordered_query1245 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 18 42 21 3 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2631
    ordered_query2835 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 42 18 21 204 2 5 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2655 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1215_1215 :
    rowColumnCheck integerGrams directData pair1215 1215 = true :=
  row_decoded_column integerGrams directData pair1215 pair1215 1215 pair_query1215.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1215 pair1215 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1215
    pair1215 21 39 21 39 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1215.permutations pair_query1215.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1215 pair1215 1215 1215 207 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1215 pair_query1215 holo_map207
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 39 39 0 0 21 39 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query2652 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1446 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 39
    21 39 207 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1446 ordered_query1446 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 21 39 21 207 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2634
    ordered_query2634 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 39 39 21 21 0 0 39 21 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2652 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2634 (by decide +kernel) )) scalar036_04)

theorem coefficient_1216_0715 :
    rowColumnCheck integerGrams directData pair1216 715 = true :=
  row_decoded_column integerGrams directData pair1216 pair0715 715 pair_query0715.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1216 pair0715 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1216
    pair0715 21 40 11 44 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1216.permutations pair_query0715.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1216 pair0715 1216 715 199 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1216 pair_query0715 holo_map199
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 11 44 40 130 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1418 ordered_query2988 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44 11 40 69 2 5 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1451 ordered_query0777 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0144
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 11 44 21 69 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2691 ordered_query2969 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 44 11 21 130 2 5 3 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2724 ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143 (by decide +kernel) )) scalar036_00)

theorem coefficient_1216_1125 :
    rowColumnCheck integerGrams directData pair1216 1125 = true :=
  row_decoded_column integerGrams directData pair1216 pair1125 1125 pair_query1125.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1216 pair1125 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1216
    pair1125 21 40 19 42 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1216.permutations pair_query1125.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1216 pair1125 1216 1125 199 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1216 pair_query1125 holo_map199
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 42 40 196 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1426 ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 42 19 40 3 2 6 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1449 ordered_query1313 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 19 42 21 3 2 13 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2699
    ordered_query2835 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42 19 21 196 2 5 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2722 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1216_1216 :
    rowColumnCheck integerGrams directData pair1216 1216 = true :=
  row_decoded_column integerGrams directData pair1216 pair1216 1216 pair_query1216.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1216 pair1216 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1216
    pair1216 21 40 21 40 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1216.permutations pair_query1216.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1216 pair1216 1216 1216 199 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1216 pair_query1216 holo_map199
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 40 40 0 0 21 40 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1447 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 40
    21 40 199 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1447 ordered_query1447 mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 21 40 21 199 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2701
    ordered_query2701 mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 21 21 0 0 40 21 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query2720 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2701 (by decide +kernel) )) scalar036_04)

theorem coefficient_1217_0770 :
    rowColumnCheck integerGrams directData pair1217 770 = true :=
  row_decoded_column integerGrams directData pair1217 pair0770 770 pair_query0770.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair0770 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1217 pair0770 21 41 12 44 0 0 0 0 0 pair_query1217.permutations pair_query0770.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1217 pair0770 1217 770 67 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1217 pair_query0770 holo_map067 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    12 44 41 6 2 18 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1419 ordered_query2989 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 44 12 41 69 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1451 ordered_query0845 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 12 44 21 69 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2759 ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 44 12 21 6 2 5 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2791 ordered_query0825 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_1217_0979 :
    rowColumnCheck integerGrams directData pair1217 979 = true :=
  row_decoded_column integerGrams directData pair1217 pair0979 979 pair_query0979.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair0979 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1217 pair0979 21 41 16 43 0 0 0 0 0 pair_query1217.permutations pair_query0979.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1217 pair0979 1217 979 67 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1217 pair_query0979 holo_map067 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    16 43 41 68 1 14 37 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1423 ordered_query2922 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0597 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 43 16 41 7 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1450 ordered_query1113 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 16 43 21 7 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2763 ordered_query2902 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 43 16 21 68 1 27 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2790 ordered_query1093 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1084 (by decide +kernel) )) scalar065_10)

theorem coefficient_1217_1172 :
    rowColumnCheck integerGrams directData pair1217 1172 = true :=
  row_decoded_column integerGrams directData pair1217 pair1172 1172 pair_query1172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1172 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1217
    pair1172 21 41 20 42 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1217.permutations pair_query1172.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1217 pair1172 1217 1172 67 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1172
    holo_map067 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 42 41 64 1 24 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1427 ordered_query2855 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0987 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    42 20 41 3 2 6 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1449 ordered_query1381 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 20 42 21 3 2 14 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2767 ordered_query2835 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0407 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 42 20 21 64 1 37 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2789 ordered_query1361 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1514 (by decide +kernel) )) scalar036_01)

theorem coefficient_1217_1217 :
    rowColumnCheck integerGrams directData pair1217 1217 = true :=
  row_decoded_column integerGrams directData pair1217 pair1217 1217 pair_query1217.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1217 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1217
    pair1217 21 41 21 41 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1217.permutations pair_query1217.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1217 pair1217 1217 1217 67 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1217 holo_map067
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 41 41 0 0 21 41 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query2788 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1448 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 41
    21 41 67 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1448 ordered_query1448 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 21 41 21 67 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2768
    ordered_query2768 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 41 21 21 0 0 41 21 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2788 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2768 (by decide +kernel) )) scalar056_13)

theorem coefficient_1217_1258 :
    rowColumnCheck integerGrams directData pair1217 1258 = true :=
  row_decoded_column integerGrams directData pair1217 pair1258 1258 pair_query1258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1258 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1217 pair1258 21 41 22 37 0 0 0 0 0 pair_query1217.permutations pair_query1258.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1217 pair1258 1217 1258 67 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1258 holo_map067 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    22 37 41 4 1 24 7 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1429 ordered_query2520 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0967 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 37 22 41 71 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1444 ordered_query1515 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 22 37 21 71 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2769 ordered_query2500 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 37 22 21 4 1 17 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2784 ordered_query1495 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0714 (by decide +kernel) )) scalar065_10)

theorem coefficient_1217_1554 :
    rowColumnCheck integerGrams directData pair1217 1554 = true :=
  row_decoded_column integerGrams directData pair1217 pair1554 1554 pair_query1554.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1554 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1217 pair1554 21 41 29 46 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1217.permutations
    pair_query1554.permutations (row_hnum_of_cached_queries integerGrams directData pair1217 pair1554 1217 1554 67 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1217
    pair_query1554 holo_map067 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 29 46 41 36 2 26 14 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1436 ordered_query3123 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 46 29 41 103 3 5 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1453 ordered_query1984 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 29 46 21 103 3 9 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2776 ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41
    46 29 21 36 2 5 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2793 ordered_query1964 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0163 (by decide +kernel) )) scalar056_02)

theorem coefficient_1217_1791 :
    rowColumnCheck integerGrams directData pair1217 1791 = true :=
  row_decoded_column integerGrams directData pair1217 pair1791 1791 pair_query1791.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1791 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1217
    pair1791 21 41 36 45 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1217.permutations pair_query1791.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1217 pair1791 1217 1791 67 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1791 holo_map067
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 36 45 41 38 2 22 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1443 ordered_query3056 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 45 36 41 101 3 6 4 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1452 ordered_query2453 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 36 45 21 101 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2783
    ordered_query3036 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 45 36 21 38 2 5 27 28
    1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2792 ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0167
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1217_2184 :
    rowColumnCheck integerGrams directData pair1217 2184 = true :=
  row_decoded_column integerGrams directData pair1217 pair2184 2184 pair_query2184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair2184 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1217
    pair2184 21 41 53 64 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1217.permutations pair_query2184.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1217 pair2184 1217 2184 67 3 3 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1217 pair_query2184 holo_map067
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 53 64 41 23 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1460 ordered_query4329 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 64 53 41 84 2 5 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1471 ordered_query3592 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0163 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 53 64 21 84 2 26 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2800
    ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 64 53 21 23 3 14 10
    18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2811 ordered_query3572 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1217_2196 :
    rowColumnCheck integerGrams directData pair1217 2196 = true :=
  row_decoded_column integerGrams directData pair1217 pair2196 2196 pair_query2196.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair2196 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1217 pair2196 21 41 54 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1217.permutations
    pair_query2196.permutations (row_hnum_of_cached_queries integerGrams directData pair1217 pair2196 1217 2196 67 3 3 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1217
    pair_query2196 holo_map067 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54 63 41 85 2 5 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1461 ordered_query4262 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    63 54 41 22 3 3 15 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1470 ordered_query3659 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 41 54 63 21 22 3 16 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2801 ordered_query4242 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 41 63 54 21 85 2 22 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2810 ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) )) scalar056_02)

theorem coefficient_1218_0044 :
    rowColumnCheck integerGrams directData pair1218 44 = true :=
  row_decoded_column integerGrams directData pair1218 pair0044 44 pair_query0044.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair0044 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1218 pair0044 21 42 0 44 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1218.permutations
    pair_query0044.permutations (row_hnum_of_cached_queries integerGrams directData pair1218 pair0044 1218 44 3 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1218
    pair_query0044 holo_map003 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 0 44 42 70 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1407 ordered_query2990 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    44 0 42 69 2 5 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1451 ordered_query0042 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 0 44 21 69 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2814
    ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 44 0 21 70 2 5 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2858 ordered_query0021 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0140
    (by decide +kernel) )) scalar063_04)

theorem coefficient_1218_0973 :
    rowColumnCheck integerGrams directData pair1218 973 = true :=
  row_decoded_column integerGrams directData pair1218 pair0973 973 pair_query0973.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair0973 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1218 pair0973 21 42 16 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1218.permutations
    pair_query0973.permutations (row_hnum_of_cached_queries integerGrams directData pair1218 pair0973 1218 973 3 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1218
    pair_query0973 holo_map003 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 37 42 68 1 14 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1423 ordered_query2521 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0567 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    37 16 42 71 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1444 ordered_query1114 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 16 37 21 71 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2830
    ordered_query2500 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 37 16 21 68 1 17 4 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2851 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0684
    (by decide +kernel) )) scalar063_03)

theorem coefficient_1218_1024 :
    rowColumnCheck integerGrams directData pair1218 1024 = true :=
  row_decoded_column integerGrams directData pair1218 pair1024 1024 pair_query1024.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1024 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1218 pair1024 21 42 17 38 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1218.permutations
    pair_query1024.permutations (row_hnum_of_cached_queries integerGrams directData pair1218 pair1024 1218 1024 3 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1218
    pair_query1024 holo_map003 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 38 42 76 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1424 ordered_query2588 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    38 17 42 79 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1445 ordered_query1181 mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 17 38 21 79 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2831
    ordered_query2567 mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 38 17 21 76 2 14 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2852 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1218_1074 :
    rowColumnCheck integerGrams directData pair1218 1074 = true :=
  row_decoded_column integerGrams directData pair1218 pair1074 1074 pair_query1074.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1074 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1218 pair1074 21 42 18 39 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1218.permutations
    pair_query1074.permutations (row_hnum_of_cached_queries integerGrams directData pair1218 pair1074 1218 1074 3 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1218
    pair_query1074 holo_map003 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 39 42 204 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1425 ordered_query2655 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    39 18 42 207 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1446 ordered_query1248 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 18 39 21 207 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2832
    ordered_query2634 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 39 18 21 204 2 14 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2853 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1218_1123 :
    rowColumnCheck integerGrams directData pair1218 1123 = true :=
  row_decoded_column integerGrams directData pair1218 pair1123 1123 pair_query1123.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1123 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1218 pair1123 21 42 19 40 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1218.permutations
    pair_query1123.permutations (row_hnum_of_cached_queries integerGrams directData pair1218 pair1123 1218 1123 3 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1218
    pair_query1123 holo_map003 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 40 42 196 2 11 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1426 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    40 19 42 199 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1447 ordered_query1315 mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 19 40 21 199 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2833
    ordered_query2701 mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 19 21 196 2 14 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2854 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0394
    (by decide +kernel) )) scalar063_05)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
