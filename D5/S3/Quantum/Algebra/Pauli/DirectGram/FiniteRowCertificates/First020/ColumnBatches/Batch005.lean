/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch005.coefficient_1177_0312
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart05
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1177_0312 :
    rowColumnCheck integerGrams directData pair1177 312 = true :=
  row_decoded_column integerGrams directData pair1177 pair0312 312 pair_query0312.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair0312 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1177
    pair0312 20 47 4 54 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1177.permutations pair_query0312.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1177 pair0312 1177 312 23 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1177 pair_query0312 holo_map023
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4 54 47 2 1 14 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1344 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0578 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 54
    4 47 21 2 5 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1394 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4 54 20 21 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3153 ordered_query3638 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 54 4 20 2 1 8 4 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3203 ordered_query0288 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0324 (by decide +kernel) ))
    scalar036_02)

theorem coefficient_1177_0987 :
    rowColumnCheck integerGrams directData pair1177 987 = true :=
  row_decoded_column integerGrams directData pair1177 pair0987 987 pair_query0987.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair0987 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1177
    pair0987 20 47 16 51 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1177.permutations pair_query0987.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1177 pair0987 1177 987 23 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1177 pair_query0987 holo_map023
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 51 47 4 1 14 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1356 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0578 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 51 16 47 19 2 5 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1391 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 16 51 20 19 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3165
    ordered_query3437 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 16 20 4 1 8 4 40 1
    1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3200 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0324
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1177_1177 :
    rowColumnCheck integerGrams directData pair1177 1177 = true :=
  row_decoded_column integerGrams directData pair1177 pair1177 1177 pair_query1177.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1177 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1177 pair1177 20 47 20 47 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1177.permutations
    pair_query1177.permutations (row_hnum_of_cached_queries integerGrams directData pair1177 pair1177 1177 1177 23 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1177
    pair_query1177 holo_map023 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 47 47 0 0 20 47 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1360 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1387 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 47 20 47 23 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1387 ordered_query1387 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 20 47 20 23 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3169 ordered_query3169 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    47 20 20 0 0 47 20 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3196 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3169 (by decide +kernel) )) scalar036_03)

theorem coefficient_1177_1229 :
    rowColumnCheck integerGrams directData pair1177 1229 = true :=
  row_decoded_column integerGrams directData pair1177 pair1229 1229 pair_query1229.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1229 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1177 pair1229 20 47 21 53 0 0 0 0 0 pair_query1177.permutations pair_query1229.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1177 pair1229 1177 1229 23 3 2 3 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1229 holo_map023 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21
    53 47 64 1 34 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1378 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 53 21 47 87 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1393 ordered_query1454 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 21 53 20 87 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3170 ordered_query3571 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 21 20 64 1 8 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3202 ordered_query1427 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0344 (by decide +kernel) )) scalar065_10)

theorem coefficient_1177_1273 :
    rowColumnCheck integerGrams directData pair1177 1273 = true :=
  row_decoded_column integerGrams directData pair1177 pair1273 1273 pair_query1273.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1273 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1177 pair1273 20 47 22 52 0 0 0 0 0 pair_query1177.permutations pair_query1273.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1177 pair1273 1177 1273 23 3 2 4 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1273 holo_map023 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22
    52 47 68 1 24 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0978 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 52 22 47 83 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1392 ordered_query1521 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 22 52 20 83 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3171 ordered_query3504 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 22 20 68 1 8 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3201 ordered_query1494 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0354 (by decide +kernel) )) scalar065_10)

theorem coefficient_1177_1487 :
    rowColumnCheck integerGrams directData pair1177 1487 = true :=
  row_decoded_column integerGrams directData pair1177 pair1487 1487 pair_query1487.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1487 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1177 pair1487 20 47 27 56 0 0 0 0 0 pair_query1177.permutations pair_query1487.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1177 pair1487 1177 1487 23 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1487 holo_map023 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 27
    56 47 32 1 34 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1367 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1378 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 56 27 47 55 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1396 ordered_query1856 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 27 56 20 55 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3176 ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 56 27 20 32 1 8 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3205 ordered_query1829
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0344 (by decide +kernel) )) scalar065_10)

theorem coefficient_1177_1738 :
    rowColumnCheck integerGrams directData pair1177 1738 = true :=
  row_decoded_column integerGrams directData pair1177 pair1738 1738 pair_query1738.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1738 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1177 pair1738 20 47 34 55 0 0 0 0 0 pair_query1177.permutations pair_query1738.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1177 pair1738 1177 1738 23 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1738 holo_map023 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 34
    55 47 34 1 24 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0978 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 55 34 47 53 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1395 ordered_query2325 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 34 55 20 53 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3183 ordered_query3705
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 55 34 20 34 1 8 34 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3204 ordered_query2298 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0354 (by decide +kernel) )) scalar065_10)

theorem coefficient_1177_1950 :
    rowColumnCheck integerGrams directData pair1177 1950 = true :=
  row_decoded_column integerGrams directData pair1177 pair1950 1950 pair_query1950.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1950 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1177 pair1950 20 47 41 64 0 0 0 0 0 pair_query1177.permutations pair_query1950.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1177 pair1950 1177 1950 23 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1950 holo_map023 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    41 64 47 3 2 5 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1381 ordered_query4335 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 64 41 47 20 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1404 ordered_query2794 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 41 64 20 20 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query4308
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 64 41 20 3 2 20 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3213 ordered_query2767 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )) scalar065_10)

theorem coefficient_1177_2019 :
    rowColumnCheck integerGrams directData pair1177 2019 = true :=
  row_decoded_column integerGrams directData pair1177 pair2019 2019 pair_query2019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair2019 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1177 pair2019 20 47 44 61 0 0 0 0 0 pair_query1177.permutations pair_query2019.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1177 pair2019 1177 2019 23 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1177 pair_query2019 holo_map023 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    44 61 47 5 2 5 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1384 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 61 44 47 18 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1401 ordered_query2995 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 44 61 20 18 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3193 ordered_query4107
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 61 44 20 5 2 20 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3210 ordered_query2968 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )) scalar065_10)

theorem coefficient_1178_0374 :
    rowColumnCheck integerGrams directData pair1178 374 = true :=
  row_decoded_column integerGrams directData pair1178 pair0374 374 pair_query0374.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1178 pair0374 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1178
    pair0374 20 48 5 54 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1178.permutations pair_query0374.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1178 pair0374 1178 374 31 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1178 pair_query0374 holo_map031
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 54 48 10 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1345 ordered_query3666 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 54 5 48 21 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1394 ordered_query0383 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 5 54 20 21 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3221 ordered_query3638 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 54 5 20 10 2 6 2 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3270 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0170 (by decide +kernel) )) scalar036_00)

theorem coefficient_1178_1037 :
    rowColumnCheck integerGrams directData pair1178 1037 = true :=
  row_decoded_column integerGrams directData pair1178 pair1037 1037 pair_query1037.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1178 pair1037 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1178
    pair1037 20 48 17 51 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1178.permutations pair_query1037.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1178 pair1037 1178 1037 31 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1178 pair_query1037 holo_map031
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 51 48 12 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1357 ordered_query3465 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 51 17 48 19 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1391 ordered_query1187 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 17 51 20 19 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3233
    ordered_query3437 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 51 17 20 12 2 6 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3267 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0170
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1178_1178 :
    rowColumnCheck integerGrams directData pair1178 1178 = true :=
  row_decoded_column integerGrams directData pair1178 pair1178 1178 pair_query1178.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1178 pair1178 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1178
    pair1178 20 48 20 48 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1178.permutations pair_query1178.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1178 pair1178 1178 1178 31 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1178 pair_query1178 holo_map031
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 48 48 0 0 20 48 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 48
    20 48 31 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1388 ordered_query1388 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 20 48 20 31 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3236
    ordered_query3236 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 20 20 0 0 48 20 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3264 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3236 (by decide +kernel) )) scalar036_04)

theorem coefficient_1179_0435 :
    rowColumnCheck integerGrams directData pair1179 435 = true :=
  row_decoded_column integerGrams directData pair1179 pair0435 435 pair_query0435.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1179 pair0435 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1179
    pair0435 20 49 6 54 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1179.permutations pair_query0435.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1179 pair0435 1179 435 159 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1179 pair_query0435 holo_map159
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 6 54 49 138 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1346 ordered_query3667 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 54 6 49 21 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1394 ordered_query0451 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 6 54 20 21 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3289 ordered_query3638 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 54 6 20 138 2 6 2 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3337 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0170 (by decide +kernel) )) scalar036_00)

theorem coefficient_1179_1086 :
    rowColumnCheck integerGrams directData pair1179 1086 = true :=
  row_decoded_column integerGrams directData pair1179 pair1086 1086 pair_query1086.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1179 pair1086 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1179
    pair1086 20 49 18 51 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1179.permutations pair_query1086.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1179 pair1086 1179 1086 159 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1179 pair_query1086 holo_map159
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 51 49 140 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1358 ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 51 18 49 19 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1391 ordered_query1255 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 18 51 20 19 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3301
    ordered_query3437 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51 18 20 140 2 6 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3334 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0170
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1179_1179 :
    rowColumnCheck integerGrams directData pair1179 1179 = true :=
  row_decoded_column integerGrams directData pair1179 pair1179 1179 pair_query1179.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1179 pair1179 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1179
    pair1179 20 49 20 49 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1179.permutations pair_query1179.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1179 pair1179 1179 1179 159 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1179 pair_query1179 holo_map159
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 49 49 0 0 20 49 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1389 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 49
    20 49 159 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1389 ordered_query1389 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 20 49 20 159 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3303
    ordered_query3303 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 20 20 0 0 49 20 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3332 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3303 (by decide +kernel) )) scalar036_04)

theorem coefficient_1180_0495 :
    rowColumnCheck integerGrams directData pair1180 495 = true :=
  row_decoded_column integerGrams directData pair1180 pair0495 495 pair_query0495.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1180 pair0495 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1180
    pair0495 20 50 7 54 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1180.permutations pair_query0495.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1180 pair0495 1180 495 151 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1180 pair_query0495 holo_map151
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 54 50 130 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1347 ordered_query3668 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 54 7 50 21 2 5 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1394 ordered_query0519 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0144
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 7 54 20 21 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3357 ordered_query3638 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 54 7 20 130 2 6 2 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3404 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0170 (by decide +kernel) )) scalar036_00)

theorem coefficient_1180_1134 :
    rowColumnCheck integerGrams directData pair1180 1134 = true :=
  row_decoded_column integerGrams directData pair1180 pair1134 1134 pair_query1134.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1180 pair1134 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1180
    pair1134 20 50 19 51 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1180.permutations pair_query1134.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1180 pair1134 1180 1134 151 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1180 pair_query1134 holo_map151
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 51 50 132 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1359 ordered_query3467 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 51 19 50 19 2 5 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1391 ordered_query1323 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 19 51 20 19 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3369
    ordered_query3437 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 51 19 20 132 2 6 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3401 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0170
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1180_1180 :
    rowColumnCheck integerGrams directData pair1180 1180 = true :=
  row_decoded_column integerGrams directData pair1180 pair1180 1180 pair_query1180.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1180 pair1180 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1180
    pair1180 20 50 20 50 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1180.permutations pair_query1180.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1180 pair1180 1180 1180 151 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1180 pair_query1180 holo_map151
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 50 50 0 0 20 50 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 50
    20 50 151 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1390 ordered_query1390 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 20 50 20 151 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3370
    ordered_query3370 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 20 20 0 0 50 20 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3400 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3370 (by decide +kernel) )) scalar036_04)

theorem coefficient_1181_0054 :
    rowColumnCheck integerGrams directData pair1181 54 = true :=
  row_decoded_column integerGrams directData pair1181 pair0054 54 pair_query0054.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair0054 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1181 pair0054 20 51 0 54 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1181.permutations
    pair_query0054.permutations (row_hnum_of_cached_queries integerGrams directData pair1181 pair0054 1181 54 19 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1181
    pair_query0054 holo_map019 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 0 54 51 6 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1340 ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    54 0 51 21 2 5 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1394 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 54 20 21 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3417
    ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 54 0 20 6 2 6 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3471 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0168
    (by decide +kernel) )) scalar063_04)

theorem coefficient_1181_0983 :
    rowColumnCheck integerGrams directData pair1181 983 = true :=
  row_decoded_column integerGrams directData pair1181 pair0983 983 pair_query0983.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair0983 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1181 pair0983 20 51 16 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1181.permutations
    pair_query0983.permutations (row_hnum_of_cached_queries integerGrams directData pair1181 pair0983 1181 983 19 2 5 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1181
    pair_query0983 holo_map019 holo_dim2 holo_nums2 entry_holo2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 16 47 51 4 1 14 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1356 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0568 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    47 16 51 23 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1387 ordered_query1123 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 16 47 20 23 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3433
    ordered_query3169 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 16 20 4 1 18 4 40 1 1
    14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3464 ordered_query1092 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0724
    (by decide +kernel) )) scalar063_03)

theorem coefficient_1181_1034 :
    rowColumnCheck integerGrams directData pair1181 1034 = true :=
  row_decoded_column integerGrams directData pair1181 pair1034 1034 pair_query1034.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1034 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1181 pair1034 20 51 17 48 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1181.permutations
    pair_query1034.permutations (row_hnum_of_cached_queries integerGrams directData pair1181 pair1034 1181 1034 19 2 5 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1181
    pair_query1034 holo_map019 holo_dim2 holo_nums2 entry_holo2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 17 48 51 12 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1357 ordered_query3267 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    48 17 51 31 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1388 ordered_query1190 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 17 48 20 31 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3434
    ordered_query3236 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 48 17 20 12 2 15 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3465 ordered_query1159 mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0422
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1181_1084 :
    rowColumnCheck integerGrams directData pair1181 1084 = true :=
  row_decoded_column integerGrams directData pair1181 pair1084 1084 pair_query1084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1084 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1181 pair1084 20 51 18 49 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1181.permutations
    pair_query1084.permutations (row_hnum_of_cached_queries integerGrams directData pair1181 pair1084 1181 1084 19 2 5 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1181
    pair_query1084 holo_map019 holo_dim2 holo_nums2 entry_holo2_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 18 49 51 140 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1358 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    49 18 51 159 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1389 ordered_query1257 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 18 49 20 159 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3435
    ordered_query3303 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 18 20 140 2 15 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3466 ordered_query1226 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0422
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1181_1133 :
    rowColumnCheck integerGrams directData pair1181 1133 = true :=
  row_decoded_column integerGrams directData pair1181 pair1133 1133 pair_query1133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1133 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1181 pair1133 20 51 19 50 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1181.permutations
    pair_query1133.permutations (row_hnum_of_cached_queries integerGrams directData pair1181 pair1133 1181 1133 19 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1181
    pair_query1133 holo_map019 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 19 50 51 132 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1359 ordered_query3401 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    50 19 51 151 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1390 ordered_query1324 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 19 50 20 151 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3436
    ordered_query3370 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 50 19 20 132 2 15 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3467 ordered_query1293 mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0422
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1181_1181 :
    rowColumnCheck integerGrams directData pair1181 1181 = true :=
  row_decoded_column integerGrams directData pair1181 pair1181 1181 pair_query1181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1181 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1181
    pair1181 20 51 20 51 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1181.permutations pair_query1181.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1181 pair1181 1181 1181 19 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1181 holo_map019
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 51 51 0 0 20 51 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 51
    20 51 19 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1391 ordered_query1391 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 20 51 20 19 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query3437 ordered_query3437 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 51 20 20 0 0 51 20 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3468 ordered_query1360 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3437 (by decide +kernel) )) scalar063_06)

theorem coefficient_1181_1228 :
    rowColumnCheck integerGrams directData pair1181 1228 = true :=
  row_decoded_column integerGrams directData pair1181 pair1228 1228 pair_query1228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1228 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1181 pair1228 20 51 21 52 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1181.permutations
    pair_query1228.permutations (row_hnum_of_cached_queries integerGrams directData pair1181 pair1228 1181 1228 19 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1181
    pair_query1228 holo_map019 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 52 51 64 1 34 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1361 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1388 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 52 21 51 83 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1392 ordered_query1458 mixed_map083
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 21 52 20 83 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3438 ordered_query3504 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 52 21 20 64 1 38 24 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3469 ordered_query1427 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1544 (by decide +kernel) )) scalar063_00)

theorem coefficient_1181_1274 :
    rowColumnCheck integerGrams directData pair1181 1274 = true :=
  row_decoded_column integerGrams directData pair1181 pair1274 1274 pair_query1274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1274 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1181 pair1274 20 51 22 53 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1181.permutations
    pair_query1274.permutations (row_hnum_of_cached_queries integerGrams directData pair1181 pair1274 1181 1274 19 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1181
    pair_query1274 holo_map019 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 53 51 68 1 24 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1362 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0998 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 53 22 51 87 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1393 ordered_query1525 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 22 53 20 87 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3439 ordered_query3571 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 53 22 20 68 1 28 34 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3470 ordered_query1494 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1154 (by decide +kernel) )) scalar063_00)

theorem coefficient_1181_1321 :
    rowColumnCheck integerGrams directData pair1181 1321 = true :=
  row_decoded_column integerGrams directData pair1181 pair1321 1321 pair_query1321.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1321 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1181 pair1321 20 51 23 56 0 0 0 0 0 pair_query1181.permutations pair_query1321.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1181 pair1321 1181 1321 19 2 5 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1321 holo_map019 holo_dim2 holo_nums2 entry_holo2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 23
    56 51 36 2 25 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1363 ordered_query3803 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 56 23 51 55 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1396 ordered_query1592 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 23 56 20 55 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3440 ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 56 23 20 36 2 6 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3473 ordered_query1561
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) )) scalar065_10)

theorem coefficient_1181_1600 :
    rowColumnCheck integerGrams directData pair1181 1600 = true :=
  row_decoded_column integerGrams directData pair1181 pair1600 1600 pair_query1600.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1600 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1181 pair1600 20 51 30 55 0 0 0 0 0 pair_query1181.permutations pair_query1600.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1181 pair1600 1181 1600 19 2 5 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1600 holo_map019 holo_dim2 holo_nums2 entry_holo2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 30
    55 51 38 2 21 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query3736 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 55 30 51 53 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1395 ordered_query2061 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 30 55 20 53 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3447 ordered_query3705
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 55 30 20 38 2 6 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3472 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_1181_1840 :
    rowColumnCheck integerGrams directData pair1181 1840 = true :=
  row_decoded_column integerGrams directData pair1181 pair1840 1840 pair_query1840.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1840 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1181 pair1840 20 51 37 64 0 0 0 0 0 pair_query1181.permutations pair_query1840.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1181 pair1840 1181 1840 19 2 5 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1840 holo_map019 holo_dim2 holo_nums2 entry_holo2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 37 64 51 7 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1377 ordered_query4339 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 64 37 51 20 2 5 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1404 ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 37 64 20 20 2 21 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query4308
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 64 37 20 7 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3481 ordered_query2499 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_1181_2015 :
    rowColumnCheck integerGrams directData pair1181 2015 = true :=
  row_decoded_column integerGrams directData pair1181 pair2015 2015 pair_query2015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair2015 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1181 pair2015 20 51 44 57 0 0 0 0 0 pair_query1181.permutations pair_query2015.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1181 pair2015 1181 2015 19 2 5 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1181 pair_query2015 holo_map019 holo_dim2 holo_nums2 entry_holo2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 44 57 51 5 2 5 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1384 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 57 44 51 22 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1397 ordered_query2999 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 44 57 20 22 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3461 ordered_query3839
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 57 44 20 5 2 21 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3474 ordered_query2968 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) )) scalar065_10)

theorem coefficient_1181_2046 :
    rowColumnCheck integerGrams directData pair1181 2046 = true :=
  row_decoded_column integerGrams directData pair1181 pair2046 2046 pair_query2046.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair2046 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1181
    pair2046 20 51 45 66 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1181.permutations pair_query2046.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1181 pair2046 1181 2046 19 2 5 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1181 pair_query2046 holo_map019
    holo_dim2 holo_nums2 entry_holo2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 45 66 51 37 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1385 ordered_query4473 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 66
    45 51 54 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1406 ordered_query3066 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 45 66 20 54 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query3462 ordered_query4442 First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 66 45 20 37 3 14 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3483 ordered_query3035 First066Data.first066_mixed_map037
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_01)

theorem coefficient_1181_2066 :
    rowColumnCheck integerGrams directData pair1181 2066 = true :=
  row_decoded_column integerGrams directData pair1181 pair2066 2066 pair_query2066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair2066 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1181 pair2066 20 51 46 65 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1181.permutations
    pair_query2066.permutations (row_hnum_of_cached_queries integerGrams directData pair1181 pair2066 1181 2066 19 2 5 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1181
    pair_query2066 holo_map019 holo_dim2 holo_nums2 entry_holo2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 46 65 51 39 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1386 ordered_query4406 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    65 46 51 52 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1405 ordered_query3133 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 46 65 20 52 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3463 ordered_query4375 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 65 46 20 39 3 14 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3482 ordered_query3102 mixed_map039 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_1182_0780 :
    rowColumnCheck integerGrams directData pair1182 780 = true :=
  row_decoded_column integerGrams directData pair1182 pair0780 780 pair_query0780.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair0780 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1182 pair0780 20 52 12 54 0 0 0 0 0 pair_query1182.permutations pair_query0780.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1182 pair0780 1182 780 83 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1182 pair_query0780 holo_map083 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    12 54 52 70 2 18 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1352 ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 54 12 52 21 2 5 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1394 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 54 20 21 2 18 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54 12 20 70 2 6 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3538 ordered_query0824 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) )) scalar065_10)

theorem coefficient_1182_0989 :
    rowColumnCheck integerGrams directData pair1182 989 = true :=
  row_decoded_column integerGrams directData pair1182 pair0989 989 pair_query0989.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair0989 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1182 pair0989 20 52 16 53 0 0 0 0 0 pair_query1182.permutations pair_query0989.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1182 pair0989 1182 989 83 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1182 pair_query0989 holo_map083 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    16 53 52 4 1 14 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0598 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 53 16 52 87 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1393 ordered_query1124 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 16 53 20 87 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3500 ordered_query3571 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 53 16 20 4 1 28 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3537 ordered_query1092 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1124 (by decide +kernel) )) scalar065_10)

theorem coefficient_1182_1182 :
    rowColumnCheck integerGrams directData pair1182 1182 = true :=
  row_decoded_column integerGrams directData pair1182 pair1182 1182 pair_query1182.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair1182 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1182
    pair1182 20 52 20 52 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1182.permutations pair_query1182.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1182 pair1182 1182 1182 83 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1182 pair_query1182 holo_map083
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 52 52 0 0 20 52 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1392 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 52
    20 52 83 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1392 ordered_query1392 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 20 52 20 83 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3504
    ordered_query3504 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 20 20 0 0 52 20 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3536 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3504 (by decide +kernel) )) scalar056_13)

theorem coefficient_1182_1227 :
    rowColumnCheck integerGrams directData pair1182 1227 = true :=
  row_decoded_column integerGrams directData pair1182 pair1227 1227 pair_query1227.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair1227 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1182
    pair1227 20 52 21 51 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1182.permutations pair_query1227.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1182 pair1227 1182 1227 83 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1182 pair_query1227
    holo_map083 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 21 51 52 64 1 34 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1361 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1398 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    51 21 52 19 2 5 6 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1391 ordered_query1459 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 21 51 20 19 2 15 14 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3505 ordered_query3437 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0434 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 51 21 20 64 1 28 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3535 ordered_query1427 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1144 (by decide +kernel) )) scalar036_01)

theorem coefficient_1182_1268 :
    rowColumnCheck integerGrams directData pair1182 1268 = true :=
  row_decoded_column integerGrams directData pair1182 pair1268 1268 pair_query1268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair1268 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1182 pair1268 20 52 22 47 0 0 0 0 0 pair_query1182.permutations pair_query1268.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1182 pair1268 1182 1268 83 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1182 pair_query1268 holo_map083 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    22 47 52 68 1 24 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1362 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0968 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 47 22 52 23 3 2 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1387 ordered_query1526 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 22 47 20 23 3 9 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3506 ordered_query3169 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 47 22 20 68 1 18 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3531 ordered_query1494
    mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0754 (by decide +kernel) )) scalar065_10)

theorem coefficient_1182_1564 :
    rowColumnCheck integerGrams directData pair1182 1564 = true :=
  row_decoded_column integerGrams directData pair1182 pair1564 1564 pair_query1564.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair1564 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1182
    pair1564 20 52 29 56 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1182.permutations pair_query1564.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1182 pair1564 1182 1564 83 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1182 pair_query1564 holo_map083
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 29 56 52 100 2 26 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1369 ordered_query3804 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 56
    29 52 55 3 5 4 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1396 ordered_query1995 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 29 56 20 55 3 9 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3513
    ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 56 29 20 100 2 6 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3540 ordered_query1963 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0191 (by decide +kernel) )) scalar056_06)

theorem coefficient_1182_1801 :
    rowColumnCheck integerGrams directData pair1182 1801 = true :=
  row_decoded_column integerGrams directData pair1182 pair1801 1801 pair_query1801.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair1801 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1182 pair1801 20 52 36 55 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1182.permutations
    pair_query1801.permutations (row_hnum_of_cached_queries integerGrams directData pair1182 pair1801 1182 1801 83 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1182
    pair_query1801 holo_map083 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 36 55 52 102 2 22 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1376 ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    55 36 52 53 3 6 4 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1395 ordered_query2464 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 36 55 20 53 3 9 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3520 ordered_query3705 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 55 36 20 102 2 6 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3539 ordered_query2432 mixed_map102 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0195 (by decide +kernel) )) scalar056_02)

theorem coefficient_1182_1999 :
    rowColumnCheck integerGrams directData pair1182 1999 = true :=
  row_decoded_column integerGrams directData pair1182 pair1999 1999 pair_query1999.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair1999 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1182
    pair1999 20 52 43 64 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1182.permutations pair_query1999.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1182 pair1999 1182 1999 83 3 4 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1182 pair_query1999
    holo_map083 holo_dim3 holo_nums3 entry_holo3_0043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 43 64 52 71 3 3 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1383 ordered_query4340 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    64 43 52 20 2 5 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1404 ordered_query2933 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 43 64 20 20 2 22 14 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3527 ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 64 43 20 71 3 14 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3548 ordered_query2901 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_05)

theorem coefficient_1182_2021 :
    rowColumnCheck integerGrams directData pair1182 2021 = true :=
  row_decoded_column integerGrams directData pair1182 pair2021 2021 pair_query2021.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair2021 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1182 pair2021 20 52 44 63 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1182.permutations
    pair_query2021.permutations (row_hnum_of_cached_queries integerGrams directData pair1182 pair2021 1182 2021 83 3 4 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1182
    pair_query2021 holo_map083 holo_dim3 holo_nums3 entry_holo3_0044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44 63 52 5 2 5 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1384 ordered_query4273 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    63 44 52 86 3 3 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1403 ordered_query3000 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 44 63 20 86 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3528 ordered_query4241 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 63 44 20 5 2 22 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3547 ordered_query2968 mixed_map005 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) )) scalar056_02)

theorem coefficient_1183_0554 :
    rowColumnCheck integerGrams directData pair1183 554 = true :=
  row_decoded_column integerGrams directData pair1183 pair0554 554 pair_query0554.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair0554 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1183 pair0554 20 53 8 54 0 0 0 0 0 pair_query1183.permutations pair_query0554.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1183 pair0554 1183 554 87 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1183 pair_query0554 holo_map087 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 8
    54 53 66 2 19 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1348 ordered_query3671 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 54 8 53 21 2 5 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1394 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 54 20 21 2 19 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3559 ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 54 8 20 66 2 6 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3605 ordered_query0556 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) )) scalar065_10)

theorem coefficient_1183_0988 :
    rowColumnCheck integerGrams directData pair1183 988 = true :=
  row_decoded_column integerGrams directData pair1183 pair0988 988 pair_query0988.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair0988 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1183 pair0988 20 53 16 52 0 0 0 0 0 pair_query1183.permutations pair_query0988.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1183 pair0988 1183 988 87 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1183 pair_query0988 holo_map087 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    16 52 53 4 1 14 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1356 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0588 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 52 16 53 83 3 4 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1392 ordered_query1125 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 16 52 20 83 3 8 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3567 ordered_query3504 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 16 20 4 1 38 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3603 ordered_query1092 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1524 (by decide +kernel) )) scalar065_10)

theorem coefficient_1183_1183 :
    rowColumnCheck integerGrams directData pair1183 1183 = true :=
  row_decoded_column integerGrams directData pair1183 pair1183 1183 pair_query1183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair1183 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1183
    pair1183 20 53 20 53 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1183.permutations pair_query1183.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1183 pair1183 1183 1183 87 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1183 pair_query1183 holo_map087
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 53 53 0 0 20 53 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1393 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 53
    20 53 87 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1393 ordered_query1393 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 20 53 20 87 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3571
    ordered_query3571 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 20 20 0 0 53 20 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3604 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3571 (by decide +kernel) )) scalar056_13)

theorem coefficient_1183_1223 :
    rowColumnCheck integerGrams directData pair1183 1223 = true :=
  row_decoded_column integerGrams directData pair1183 pair1223 1223 pair_query1223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair1223 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1183 pair1223 20 53 21 47 0 0 0 0 0 pair_query1183.permutations pair_query1223.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1183 pair1223 1183 1223 87 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1183 pair_query1223 holo_map087 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    21 47 53 64 1 34 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1361 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1368 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 47 21 53 23 3 2 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1387 ordered_query1460 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 21 47 20 23 3 10 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3572 ordered_query3169 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 21 20 64 1 18 24 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3598 ordered_query1427
    mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0744 (by decide +kernel) )) scalar065_10)

theorem coefficient_1183_1272 :
    rowColumnCheck integerGrams directData pair1183 1272 = true :=
  row_decoded_column integerGrams directData pair1183 pair1272 1272 pair_query1272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair1272 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1183
    pair1272 20 53 22 51 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1183.permutations pair_query1272.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1183 pair1272 1183 1272 87 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1183 pair_query1272
    holo_map087 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 22 51 53 68 1 24 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1362 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0988 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    51 22 53 19 2 5 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1391 ordered_query1527 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 22 51 20 19 2 16 14 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3573 ordered_query3437 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0462 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 51 22 20 68 1 38 34 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3602 ordered_query1494 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1554 (by decide +kernel) )) scalar036_01)

theorem coefficient_1183_1526 :
    rowColumnCheck integerGrams directData pair1183 1526 = true :=
  row_decoded_column integerGrams directData pair1183 pair1526 1526 pair_query1526.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair1526 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1183 pair1526 20 53 28 56 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1183.permutations
    pair_query1526.permutations (row_hnum_of_cached_queries integerGrams directData pair1183 pair1526 1183 1526 87 3 3 5 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1183
    pair_query1526 holo_map087 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 28 56 53 96 2 27 15 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1368 ordered_query3805 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 56 28 53 55 3 5 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1396 ordered_query1929 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 28 56 20 55 3 10 13 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3579 ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    56 28 20 96 2 6 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3607 ordered_query1896 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0190 (by decide +kernel) )) scalar056_02)

theorem coefficient_1183_1770 :
    rowColumnCheck integerGrams directData pair1183 1770 = true :=
  row_decoded_column integerGrams directData pair1183 pair1770 1770 pair_query1770.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair1770 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1183
    pair1770 20 53 35 55 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1183.permutations pair_query1770.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1183 pair1770 1183 1770 87 3 3 6 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1183 pair_query1770 holo_map087
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 35 55 53 98 2 23 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1375 ordered_query3738 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 55 35 53 53 3 6 3 18 (-1)
    1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1395 ordered_query2398 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 35 55 20 53 3 10 12 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3586
    ordered_query3705 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 55 35 20 98 2 6 26 28
    1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3606 ordered_query2365 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1183_1975 :
    rowColumnCheck integerGrams directData pair1183 1975 = true :=
  row_decoded_column integerGrams directData pair1183 pair1975 1975 pair_query1975.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair1975 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1183 pair1975 20 53 42 64 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1183.permutations
    pair_query1975.permutations (row_hnum_of_cached_queries integerGrams directData pair1183 pair1975 1183 1975 87 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1183
    pair_query1975 holo_map087 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 42 64 53 67 3 4 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1382 ordered_query4341 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    64 42 53 20 2 5 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1404 ordered_query2867 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 42 64 20 20 2 23 14 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query3593 ordered_query4308 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0658 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 64 42 20 67 3 14 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3615 ordered_query2834 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) )) scalar056_01)

theorem coefficient_1183_2020 :
    rowColumnCheck integerGrams directData pair1183 2020 = true :=
  row_decoded_column integerGrams directData pair1183 pair2020 2020 pair_query2020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair2020 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1183
    pair2020 20 53 44 62 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1183.permutations pair_query2020.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1183 pair2020 1183 2020 87 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1183 pair_query2020
    holo_map087 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 44 62 53 5 2 5 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1384 ordered_query4207 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 62 44 53 82 3 4 17 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1402 ordered_query3001 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 44 62 20 82 3 14 9 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3595
    ordered_query4174 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0261 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 62 44 20 5 2 23 14 28
    1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3613 ordered_query2968 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0658
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1184_0051 :
    rowColumnCheck integerGrams directData pair1184 51 = true :=
  row_decoded_column integerGrams directData pair1184 pair0051 51 pair_query0051.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0051 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1184 pair0051 20 54 0 51 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1184.permutations
    pair_query0051.permutations (row_hnum_of_cached_queries integerGrams directData pair1184 pair0051 1184 51 21 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1184
    pair_query0051 holo_map021 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 0 51 54 6 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1340 ordered_query3471 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    51 0 54 19 2 5 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1391 ordered_query0054 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 0 51 20 19 2 17 14 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3618 ordered_query3437 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0490 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 51 0 20 6 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3669 ordered_query0020 mixed_map006 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) )) scalar063_04)

theorem coefficient_1184_0305 :
    rowColumnCheck integerGrams directData pair1184 305 = true :=
  row_decoded_column integerGrams directData pair1184 pair0305 305 pair_query0305.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0305 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1184 pair0305 20 54 4 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1184.permutations
    pair_query0305.permutations (row_hnum_of_cached_queries integerGrams directData pair1184 pair0305 1184 305 21 2 5 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1184
    pair_query0305 holo_map021 holo_dim2 holo_nums2 entry_holo2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4 47 54 2 1 14 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1344 ordered_query3203 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0568 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 47 4 54 23 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1387 ordered_query0322 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 4 47 20 23 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3622 ordered_query3169 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    47 4 20 2 1 18 4 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3665 ordered_query0288 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0724 (by decide +kernel) )) scalar063_03)

theorem coefficient_1184_0368 :
    rowColumnCheck integerGrams directData pair1184 368 = true :=
  row_decoded_column integerGrams directData pair1184 pair0368 368 pair_query0368.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0368 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1184 pair0368 20 54 5 48 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1184.permutations
    pair_query0368.permutations (row_hnum_of_cached_queries integerGrams directData pair1184 pair0368 1184 368 21 2 5 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1184
    pair_query0368 holo_map021 holo_dim2 holo_nums2 entry_holo2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 5 48 54 10 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1345 ordered_query3270 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    48 5 54 31 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1388 ordered_query0389 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 5 48 20 31 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3623
    ordered_query3236 mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 48 5 20 10 2 15 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3666 ordered_query0355 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0422
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1184_0430 :
    rowColumnCheck integerGrams directData pair1184 430 = true :=
  row_decoded_column integerGrams directData pair1184 pair0430 430 pair_query0430.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0430 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1184 pair0430 20 54 6 49 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1184.permutations
    pair_query0430.permutations (row_hnum_of_cached_queries integerGrams directData pair1184 pair0430 1184 430 21 2 5 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1184
    pair_query0430 holo_map021 holo_dim2 holo_nums2 entry_holo2_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 6 49 54 138 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1346 ordered_query3337 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    49 6 54 159 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1389 ordered_query0456 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 6 49 20 159 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3624
    ordered_query3303 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 49 6 20 138 2 15 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3667 ordered_query0422 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0422
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1184_0491 :
    rowColumnCheck integerGrams directData pair1184 491 = true :=
  row_decoded_column integerGrams directData pair1184 pair0491 491 pair_query0491.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0491 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1184 pair0491 20 54 7 50 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1184.permutations
    pair_query0491.permutations (row_hnum_of_cached_queries integerGrams directData pair1184 pair0491 1184 491 21 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1184
    pair_query0491 holo_map021 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 7 50 54 130 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1347 ordered_query3404 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    50 7 54 151 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1390 ordered_query0523 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 7 50 20 151 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3625
    ordered_query3370 mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 50 7 20 130 2 15 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3668 ordered_query0489 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0422
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1184_0553 :
    rowColumnCheck integerGrams directData pair1184 553 = true :=
  row_decoded_column integerGrams directData pair1184 pair0553 553 pair_query0553.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0553 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1184 pair0553 20 54 8 53 0 0 0 0 0 pair_query1184.permutations pair_query0553.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1184 pair0553 1184 553 21 2 5 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1184 pair_query0553 holo_map021 holo_dim2 holo_nums2 entry_holo2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 8
    53 54 66 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1348 ordered_query3605 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 53 8 54 87 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1393 ordered_query0590 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 8 53 20 87 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3626 ordered_query3571 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 53 8 20 66 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3671 ordered_query0556 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_1184_0778 :
    rowColumnCheck integerGrams directData pair1184 778 = true :=
  row_decoded_column integerGrams directData pair1184 pair0778 778 pair_query0778.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0778 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1184 pair0778 20 54 12 52 0 0 0 0 0 pair_query1184.permutations pair_query0778.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1184 pair0778 1184 778 21 2 5 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1184 pair_query0778 holo_map021 holo_dim2 holo_nums2 entry_holo2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 12
    52 54 70 2 18 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1352 ordered_query3538 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 52 12 54 83 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1392 ordered_query0858 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 12 52 20 83 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3630 ordered_query3504 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 52 12 20 70 2 15 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3670 ordered_query0824 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

theorem coefficient_1184_1184 :
    rowColumnCheck integerGrams directData pair1184 1184 = true :=
  row_decoded_column integerGrams directData pair1184 pair1184 1184 pair_query1184.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1184 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1184
    pair1184 20 54 20 54 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1184.permutations pair_query1184.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1184 pair1184 1184 1184 21 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1184 pair_query1184 holo_map021
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 54 54 0 0 20 54 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1394 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 54
    20 54 21 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1394 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 20 54 20 21 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3638
    ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 20 20 0 0 54 20 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3672 ordered_query1360 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3638 (by decide +kernel) )) scalar063_06)

theorem coefficient_1184_1486 :
    rowColumnCheck integerGrams directData pair1184 1486 = true :=
  row_decoded_column integerGrams directData pair1184 pair1486 1486 pair_query1486.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1486 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1184 pair1486 20 54 27 55 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1184.permutations
    pair_query1486.permutations (row_hnum_of_cached_queries integerGrams directData pair1184 pair1486 1184 1486 21 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1184
    pair_query1486 holo_map021 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 27 55 54 32 1 34 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1367 ordered_query3739 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1388 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 55 27 54 53 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1395 ordered_query1863
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 27 55 20 53 3 13 12 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3645 ordered_query3705 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 55 27 20 32 1 38 24 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3673 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1544 (by decide +kernel) )) scalar063_00)

theorem coefficient_1184_1739 :
    rowColumnCheck integerGrams directData pair1184 1739 = true :=
  row_decoded_column integerGrams directData pair1184 pair1739 1739 pair_query1739.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1739 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1184 pair1739 20 54 34 56 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1184.permutations
    pair_query1739.permutations (row_hnum_of_cached_queries integerGrams directData pair1184 pair1739 1184 1739 21 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1184
    pair_query1739 holo_map021 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 34 56 54 34 1 24 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1374 ordered_query3806 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0998 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 56 34 54 55 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1396 ordered_query2332 mixed_map055
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 34 56 20 55 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3652 ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 54 56 34 20 34 1 28 34 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3674 ordered_query2298
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1154 (by decide +kernel) )) scalar063_00)

theorem coefficient_1184_1837 :
    rowColumnCheck integerGrams directData pair1184 1837 = true :=
  row_decoded_column integerGrams directData pair1184 pair1837 1837 pair_query1837.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1837 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1184 pair1837 20 54 37 61 0 0 0 0 0 pair_query1184.permutations pair_query1837.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1184 pair1837 1184 1837 21 2 5 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1184 pair_query1837 holo_map021 holo_dim2 holo_nums2 entry_holo2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 37 61 54 7 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1377 ordered_query4141 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 61 37 54 18 2 5 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1401 ordered_query2533 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 37 61 20 18 2 21 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3655 ordered_query4107
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 61 37 20 7 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3679 ordered_query2499 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_1184_1943 :
    rowColumnCheck integerGrams directData pair1184 1943 = true :=
  row_decoded_column integerGrams directData pair1184 pair1943 1943 pair_query1943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1943 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1184 pair1943 20 54 41 57 0 0 0 0 0 pair_query1184.permutations pair_query1943.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1184 pair1943 1184 1943 21 2 5 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1184 pair_query1943 holo_map021 holo_dim2 holo_nums2 entry_holo2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    20 41 57 54 3 2 5 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1381 ordered_query3873 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 57 41 54 22 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1397 ordered_query2801 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 41 57 20 22 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3659 ordered_query3839
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 57 41 20 3 2 21 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3675 ordered_query2767 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) )) scalar065_10)

theorem coefficient_1184_1974 :
    rowColumnCheck integerGrams directData pair1184 1974 = true :=
  row_decoded_column integerGrams directData pair1184 pair1974 1974 pair_query1974.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1974 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1184
    pair1974 20 54 42 63 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1184.permutations pair_query1974.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1184 pair1974 1184 1974 21 2 5 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1184 pair_query1974 holo_map021
    holo_dim2 holo_nums2 entry_holo2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 42 63 54 67 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1382 ordered_query4275 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 63 42 54 86 3 3 16 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1403 ordered_query2868 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 42 63 20 86 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3660
    ordered_query4241 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 63 42 20 67 3 15 9 18
    1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3681 ordered_query2834 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1184_1997 :
    rowColumnCheck integerGrams directData pair1184 1997 = true :=
  row_decoded_column integerGrams directData pair1184 pair1997 1997 pair_query1997.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1997 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1184 pair1997 20 54 43 62 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1184.permutations
    pair_query1997.permutations (row_hnum_of_cached_queries integerGrams directData pair1184 pair1997 1184 1997 21 2 5 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1184
    pair_query1997 holo_map021 holo_dim2 holo_nums2 entry_holo2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 43 62 54 71 3 3 16 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1383 ordered_query4208 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    62 43 54 82 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1402 ordered_query2935 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 43 62 20 82 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3661 ordered_query4174 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 62 43 20 71 3 15 10 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3680 ordered_query2901 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_1185_0314 :
    rowColumnCheck integerGrams directData pair1185 314 = true :=
  row_decoded_column integerGrams directData pair1185 pair0314 314 pair_query0314.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair0314 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1185 pair0314 20 55 4 56 0 0 0 0 0 pair_query1185.permutations pair_query0314.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1185 pair0314 1185 314 53 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1185 pair_query0314 holo_map053 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 4
    56 55 2 1 14 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1344 ordered_query3807 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0598 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 56 4 55 55 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1396 ordered_query0323 mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 4 56 20 55 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3689 ordered_query3772 mixed_map055 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 56 4 20 2 1 28 4 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3741 ordered_query0288
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1124 (by decide +kernel) )) scalar065_10)

theorem coefficient_1185_1185 :
    rowColumnCheck integerGrams directData pair1185 1185 = true :=
  row_decoded_column integerGrams directData pair1185 pair1185 1185 pair_query1185.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1185 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1185
    pair1185 20 55 20 55 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1185.permutations pair_query1185.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1185 pair1185 1185 1185 53 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1185 pair_query1185 holo_map053
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 20 55 55 0 0 20 55 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1360 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1395 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 55
    20 55 53 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1395 ordered_query1395 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 20 55 20 53 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query3705 ordered_query3705 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 55 20 20 0 0 55 20 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3740 ordered_query1360 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3705 (by decide +kernel) )) scalar056_13)

theorem coefficient_1185_1485 :
    rowColumnCheck integerGrams directData pair1185 1485 = true :=
  row_decoded_column integerGrams directData pair1185 pair1485 1485 pair_query1485.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1485 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1185
    pair1485 20 55 27 54 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1185.permutations pair_query1485.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1185 pair1485 1185 1485 53 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1185 pair_query1485
    holo_map053 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20 27 54 55 32 1 34 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1367 ordered_query3673 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1398 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 20 54 27 55 21 2 5 6 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1394 ordered_query1864 mixed_map021 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 27 54 20 21 2 15 14 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3712 ordered_query3638 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    54 27 20 32 1 28 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3739 ordered_query1829 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1144 (by decide +kernel) )) scalar036_01)

theorem coefficient_1185_1596 :
    rowColumnCheck integerGrams directData pair1185 1596 = true :=
  row_decoded_column integerGrams directData pair1185 pair1596 1596 pair_query1596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1596 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1185 pair1596 20 55 30 51 0 0 0 0 0 pair_query1185.permutations pair_query1596.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1185 pair1596 1185 1596 53 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1185 pair_query1596 holo_map053 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    30 51 55 38 2 21 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1370 ordered_query3472 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 51 30 55 19 2 5 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1391 ordered_query2065 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 30 51 20 19 2 18 14 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3715 ordered_query3437
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 51 30 20 38 2 15 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3736 ordered_query2030 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) )) scalar065_10)

theorem coefficient_1185_1730 :
    rowColumnCheck integerGrams directData pair1185 1730 = true :=
  row_decoded_column integerGrams directData pair1185 pair1730 1730 pair_query1730.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1730 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1185 pair1730 20 55 34 47 0 0 0 0 0 pair_query1185.permutations pair_query1730.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1185 pair1730 1185 1730 53 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1185 pair_query1730 holo_map053 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 20
    34 47 55 34 1 24 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1374 ordered_query3204 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0968 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 20 47 34 55 23 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1387 ordered_query2333 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 34 47 20 23 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3719 ordered_query3169 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 47 34 20 34 1 18 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3732 ordered_query2298
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0754 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
