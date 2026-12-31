/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch005
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First022/ColumnBatches/Batch005.coefficient_1274_1084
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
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

theorem coefficient_1274_1084 :
    rowColumnCheck integerGrams directData pair1274 1084 = true :=
  row_decoded_column integerGrams directData pair1274 pair1084 1084 pair_query1084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1274 pair1084 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1274 pair1084 22 53 18 49 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1274.permutations
    pair_query1084.permutations (row_hnum_of_cached_queries integerGrams directData pair1274 pair1084 1274 1084 19 2 7 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1274
    pair_query1084 holo_map019 holo_dim2 holo_nums2 entry_holo2_0101 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 49 53 200 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1492 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    49 18 53 219 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1523 ordered_query1259 mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 18 49 22 219 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3569
    ordered_query3305 mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 18 22 200 2 15 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3600 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0422
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1274_1133 :
    rowColumnCheck integerGrams directData pair1274 1133 = true :=
  row_decoded_column integerGrams directData pair1274 pair1133 1133 pair_query1133.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1274 pair1133 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1274 pair1133 22 53 19 50 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1274.permutations
    pair_query1133.permutations (row_hnum_of_cached_queries integerGrams directData pair1274 pair1133 1274 1133 19 2 7 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1274
    pair_query1133 holo_map019 holo_dim2 holo_nums2 entry_holo2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 50 53 192 2 11 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1493 ordered_query3403 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0314 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    50 19 53 211 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1524 ordered_query1326 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 19 50 22 211 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3570
    ordered_query3372 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 50 19 22 192 2 15 2 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3601 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0422
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1274_1181 :
    rowColumnCheck integerGrams directData pair1274 1181 = true :=
  row_decoded_column integerGrams directData pair1274 pair1181 1181 pair_query1181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1274 pair1181 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1274 pair1181 22 53 20 51 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1274.permutations
    pair_query1181.permutations (row_hnum_of_cached_queries integerGrams directData pair1274 pair1181 1274 1181 19 2 7 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1274
    pair_query1181 holo_map019 holo_dim2 holo_nums2 entry_holo2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 51 53 68 1 34 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1494 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1388 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 51 20 53 87 3 4 3 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1525 ordered_query1393 mixed_map087
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 20 51 22 87 3 10 9 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3571 ordered_query3439 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 51 20 22 68 1 38 24 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3602 ordered_query1362 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1544 (by decide +kernel) )) scalar063_00)

theorem coefficient_1274_1228 :
    rowColumnCheck integerGrams directData pair1274 1228 = true :=
  row_decoded_column integerGrams directData pair1274 pair1228 1228 pair_query1228.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1274 pair1228 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1274 pair1228 22 53 21 52 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1274.permutations
    pair_query1228.permutations (row_hnum_of_cached_queries integerGrams directData pair1274 pair1228 1274 1228 19 2 7 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1274
    pair_query1228 holo_map019 holo_dim2 holo_nums2 entry_holo2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 21 52 53 4 1 34 28 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1495 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    52 21 53 23 3 4 3 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1526 ordered_query1460 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 21 52 22 23 3 10 9 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3572
    ordered_query3506 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0189 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 21 22 4 1 38 24 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3603 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1544
    (by decide +kernel) )) scalar063_00)

theorem coefficient_1274_1274 :
    rowColumnCheck integerGrams directData pair1274 1274 = true :=
  row_decoded_column integerGrams directData pair1274 pair1274 1274 pair_query1274.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1274 pair1274 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1274
    pair1274 22 53 22 53 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1274.permutations pair_query1274.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1274 pair1274 1274 1274 19 2 7 7 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1274 pair_query1274 holo_map019
    holo_dim2 holo_nums2 entry_holo2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 53 53 0 0 22 53 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1527 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 53
    22 53 19 2 7 7 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1527 ordered_query1527 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 22 53 22 19 2 16 16 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query3573 ordered_query3573 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0464 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 53 22 22 0 0 53 22 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3604 ordered_query1496 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3573 (by decide +kernel) )) scalar063_06)

theorem coefficient_1274_1321 :
    rowColumnCheck integerGrams directData pair1274 1321 = true :=
  row_decoded_column integerGrams directData pair1274 pair1321 1321 pair_query1321.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1274 pair1321 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1274 pair1321 22 53 23 56 0 0 0 0 0 pair_query1274.permutations pair_query1321.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1274 pair1321 1274 1321 19 2 7 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1274 pair_query1321 holo_map019 holo_dim2 holo_nums2 entry_holo2_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 23
    56 53 96 2 25 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1497 ordered_query3805 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 56 23 53 115 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1530 ordered_query1594 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 23 56 22 115 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3574 ordered_query3774 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 56 23 22 96 2 6 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3607 ordered_query1563
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) )) scalar065_10)

theorem coefficient_1274_1600 :
    rowColumnCheck integerGrams directData pair1274 1600 = true :=
  row_decoded_column integerGrams directData pair1274 pair1600 1600 pair_query1600.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1274 pair1600 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1274 pair1600 22 53 30 55 0 0 0 0 0 pair_query1274.permutations pair_query1600.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1274 pair1600 1274 1600 19 2 7 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1274 pair_query1600 holo_map019 holo_dim2 holo_nums2 entry_holo2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 30
    55 53 98 2 21 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1504 ordered_query3738 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 55 30 53 113 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1529 ordered_query2063 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 30 55 22 113 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3581 ordered_query3707
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 55 30 22 98 2 6 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3606 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )) scalar065_10)

theorem coefficient_1274_1840 :
    rowColumnCheck integerGrams directData pair1274 1840 = true :=
  row_decoded_column integerGrams directData pair1274 pair1840 1840 pair_query1840.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1274 pair1840 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1274 pair1840 22 53 37 64 0 0 0 0 0 pair_query1274.permutations pair_query1840.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1274 pair1840 1274 1840 19 2 7 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1274 pair_query1840 holo_map019 holo_dim2 holo_nums2 entry_holo2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 37 64 53 67 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1511 ordered_query4341 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 64 37 53 80 2 5 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1538 ordered_query2532 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 37 64 22 80 2 21 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3588 ordered_query4310
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 64 37 22 67 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3615 ordered_query2501 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_1274_2015 :
    rowColumnCheck integerGrams directData pair1274 2015 = true :=
  row_decoded_column integerGrams directData pair1274 pair2015 2015 pair_query2015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1274 pair2015 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1274 pair2015 22 53 44 57 0 0 0 0 0 pair_query1274.permutations pair_query2015.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1274 pair2015 1274 2015 19 2 7 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1274 pair_query2015 holo_map019 holo_dim2 holo_nums2 entry_holo2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 44 57 53 65 2 5 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1518 ordered_query3872 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 57 44 53 82 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1531 ordered_query3001 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 44 57 22 82 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3595 ordered_query3841
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 57 44 22 65 2 21 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3608 ordered_query2970 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) )) scalar065_10)

theorem coefficient_1274_2046 :
    rowColumnCheck integerGrams directData pair1274 2046 = true :=
  row_decoded_column integerGrams directData pair1274 pair2046 2046 pair_query2046.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1274 pair2046 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1274
    pair2046 22 53 45 66 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1274.permutations pair_query2046.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1274 pair2046 1274 2046 19 2 7 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1274 pair_query2046 holo_map019
    holo_dim2 holo_nums2 entry_holo2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 45 66 53 97 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1519 ordered_query4475 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 66
    45 53 114 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1540 ordered_query3068 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 45 66 22 114 3 14 13 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query3596 ordered_query4444 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 66 45 22 97 3 14 12 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3617 ordered_query3037 First066Data.first066_mixed_map097
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_01)

theorem coefficient_1274_2066 :
    rowColumnCheck integerGrams directData pair1274 2066 = true :=
  row_decoded_column integerGrams directData pair1274 pair2066 2066 pair_query2066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1274 pair2066 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1274 pair2066 22 53 46 65 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1274.permutations
    pair_query2066.permutations (row_hnum_of_cached_queries integerGrams directData pair1274 pair2066 1274 2066 19 2 7 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1274
    pair_query2066 holo_map019 holo_dim2 holo_nums2 entry_holo2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 46 65 53 99 3 5 17 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1520 ordered_query4408 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    65 46 53 112 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1539 ordered_query3135 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 46 65 22 112 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3597 ordered_query4377 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 65 46 22 99 3 14 13 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3616 ordered_query3104 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0265 (by decide +kernel) )) scalar063_02)

theorem coefficient_1275_0053 :
    rowColumnCheck integerGrams directData pair1275 53 = true :=
  row_decoded_column integerGrams directData pair1275 pair0053 53 pair_query0053.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair0053 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1275 pair0053 22 54 0 53 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1275.permutations
    pair_query0053.permutations (row_hnum_of_cached_queries integerGrams directData pair1275 pair0053 1275 53 81 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1275
    pair_query0053 holo_map081 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 0 53 54 66 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1474 ordered_query3605 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    53 0 54 19 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1527 ordered_query0054 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 0 53 22 19 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3618 ordered_query3573 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 53 0 22 66 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3671 ordered_query0022 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) )) scalar063_04)

theorem coefficient_1275_0310 :
    rowColumnCheck integerGrams directData pair1275 310 = true :=
  row_decoded_column integerGrams directData pair1275 pair0310 310 pair_query0310.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair0310 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1275 pair0310 22 54 4 52 0 0 0 0 0 pair_query1275.permutations pair_query0310.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1275 pair0310 1275 310 81 2 5 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1275 pair_query0310 holo_map081 holo_dim2 holo_nums2 entry_holo2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    4 52 54 70 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1478 ordered_query3538 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 52 4 54 23 3 4 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1526 ordered_query0322 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 4 52 22 23 3 11 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3622 ordered_query3506 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 52 4 22 70 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3670 ordered_query0290 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_1275_0551 :
    rowColumnCheck integerGrams directData pair1275 551 = true :=
  row_decoded_column integerGrams directData pair1275 pair0551 551 pair_query0551.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair0551 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1275 pair0551 22 54 8 51 0 0 0 0 0 pair_query1275.permutations pair_query0551.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1275 pair0551 1275 551 81 2 5 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1275 pair_query0551 holo_map081 holo_dim2 holo_nums2 entry_holo2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    8 51 54 6 2 19 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1482 ordered_query3471 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 51 8 54 87 3 4 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1525 ordered_query0590 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 8 51 22 87 3 11 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3626 ordered_query3439 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0207 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 51 8 22 6 2 15 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3669 ordered_query0558 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_1275_0773 :
    rowColumnCheck integerGrams directData pair1275 773 = true :=
  row_decoded_column integerGrams directData pair1275 pair0773 773 pair_query0773.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair0773 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1275 pair0773 22 54 12 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1275.permutations
    pair_query0773.permutations (row_hnum_of_cached_queries integerGrams directData pair1275 pair0773 1275 773 81 2 5 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1275
    pair_query0773 holo_map081 holo_dim2 holo_nums2 entry_holo2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 12 47 54 2 1 16 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1486 ordered_query3203 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0648 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 47 12 54 83 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1521 ordered_query0858 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 12 47 22 83 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3630 ordered_query3171 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    47 12 22 2 1 18 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3665 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0726 (by decide +kernel) )) scalar063_03)

theorem coefficient_1275_0828 :
    rowColumnCheck integerGrams directData pair1275 828 = true :=
  row_decoded_column integerGrams directData pair1275 pair0828 828 pair_query0828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair0828 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1275 pair0828 22 54 13 48 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1275.permutations
    pair_query0828.permutations (row_hnum_of_cached_queries integerGrams directData pair1275 pair0828 1275 828 81 2 5 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1275
    pair_query0828 holo_map081 holo_dim2 holo_nums2 entry_holo2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 13 48 54 10 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1487 ordered_query3270 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    48 13 54 91 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1522 ordered_query0925 mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 13 48 22 91 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3631
    ordered_query3238 mixed_map091 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 48 13 22 10 2 15 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3666 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0424
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1275_0882 :
    rowColumnCheck integerGrams directData pair1275 882 = true :=
  row_decoded_column integerGrams directData pair1275 pair0882 882 pair_query0882.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair0882 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1275 pair0882 22 54 14 49 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1275.permutations
    pair_query0882.permutations (row_hnum_of_cached_queries integerGrams directData pair1275 pair0882 1275 882 81 2 5 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1275
    pair_query0882 holo_map081 holo_dim2 holo_nums2 entry_holo2_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 14 49 54 138 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1488 ordered_query3337 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    49 14 54 219 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1523 ordered_query0992 mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 14 49 22 219 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3632
    ordered_query3305 mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 49 14 22 138 2 15 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3667 ordered_query0960 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0424
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1275_0935 :
    rowColumnCheck integerGrams directData pair1275 935 = true :=
  row_decoded_column integerGrams directData pair1275 pair0935 935 pair_query0935.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair0935 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1275 pair0935 22 54 15 50 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1275.permutations
    pair_query0935.permutations (row_hnum_of_cached_queries integerGrams directData pair1275 pair0935 1275 935 81 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1275
    pair_query0935 holo_map081 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 15 50 54 130 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1489 ordered_query3404 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    50 15 54 211 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1524 ordered_query1059 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 15 50 22 211 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3633
    ordered_query3372 mixed_map211 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 50 15 22 130 2 15 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3668 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0424
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1275_1275 :
    rowColumnCheck integerGrams directData pair1275 1275 = true :=
  row_decoded_column integerGrams directData pair1275 pair1275 1275 pair_query1275.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair1275 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1275
    pair1275 22 54 22 54 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1275.permutations pair_query1275.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1275 pair1275 1275 1275 81 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1275 pair_query1275 holo_map081
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 54 54 0 0 22 54 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1528 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 54
    22 54 81 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1528 ordered_query1528 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 22 54 22 81 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3640
    ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 22 22 0 0 54 22 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3672 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3640 (by decide +kernel) )) scalar063_06)

theorem coefficient_1275_1563 :
    rowColumnCheck integerGrams directData pair1275 1563 = true :=
  row_decoded_column integerGrams directData pair1275 pair1563 1563 pair_query1563.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair1563 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1275 pair1563 22 54 29 55 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1275.permutations
    pair_query1563.permutations (row_hnum_of_cached_queries integerGrams directData pair1275 pair1563 1275 1563 81 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1275
    pair_query1563 holo_map081 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 29 55 54 32 1 36 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1503 ordered_query3739 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1468 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 55 29 54 113 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1529 ordered_query1997
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 29 55 22 113 3 13 12 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3647 ordered_query3707 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 55 29 22 32 1 38 26 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3673 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1546 (by decide +kernel) )) scalar063_00)

theorem coefficient_1275_1802 :
    rowColumnCheck integerGrams directData pair1275 1802 = true :=
  row_decoded_column integerGrams directData pair1275 pair1802 1802 pair_query1802.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair1802 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1275 pair1802 22 54 36 56 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1275.permutations
    pair_query1802.permutations (row_hnum_of_cached_queries integerGrams directData pair1275 pair1802 1275 1802 81 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1275
    pair_query1802 holo_map081 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 36 56 54 34 1 26 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1510 ordered_query3806 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1078 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 56 36 54 115 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1530 ordered_query2466 mixed_map115
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 36 56 22 115 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3654 ordered_query3774 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 54 56 36 22 34 1 28 36 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3674 ordered_query2434
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1156 (by decide +kernel) )) scalar063_00)

theorem coefficient_1275_1839 :
    rowColumnCheck integerGrams directData pair1275 1839 = true :=
  row_decoded_column integerGrams directData pair1275 pair1839 1839 pair_query1839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair1839 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1275 pair1839 22 54 37 63 0 0 0 0 0 pair_query1275.permutations pair_query1839.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1275 pair1839 1275 1839 81 2 5 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1275 pair_query1839 holo_map081 holo_dim2 holo_nums2 entry_holo2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 37 63 54 67 3 2 16 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1511 ordered_query4275 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 63 37 54 18 2 7 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1537 ordered_query2533 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 37 63 22 18 2 21 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3655 ordered_query4243
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 63 37 22 67 3 15 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3681 ordered_query2501 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_1275_1948 :
    rowColumnCheck integerGrams directData pair1275 1948 = true :=
  row_decoded_column integerGrams directData pair1275 pair1948 1948 pair_query1948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair1948 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1275
    pair1948 22 54 41 62 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1275.permutations pair_query1948.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1275 pair1948 1275 1948 81 2 5 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1275 pair_query1948 holo_map081
    holo_dim2 holo_nums2 entry_holo2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 41 62 54 71 3 4 16 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1515 ordered_query4208 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 62 41 54 22 3 4 16 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1536 ordered_query2801 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 41 62 22 22 3 15 9 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3659
    ordered_query4176 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 62 41 22 71 3 15 9 18
    1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3680 ordered_query2769 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1275_1972 :
    rowColumnCheck integerGrams directData pair1275 1972 = true :=
  row_decoded_column integerGrams directData pair1275 pair1972 1972 pair_query1972.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair1972 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1275 pair1972 22 54 42 61 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1275.permutations
    pair_query1972.permutations (row_hnum_of_cached_queries integerGrams directData pair1275 pair1972 1275 1972 81 2 5 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1275
    pair_query1972 holo_map081 holo_dim2 holo_nums2 entry_holo2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 42 61 54 7 3 4 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1516 ordered_query4141 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    61 42 54 86 3 4 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1535 ordered_query2868 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 42 61 22 86 3 15 9 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3660 ordered_query4109 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 61 42 22 7 3 15 9 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3679 ordered_query2836 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0279 (by decide +kernel) )) scalar063_02)

theorem coefficient_1275_1992 :
    rowColumnCheck integerGrams directData pair1275 1992 = true :=
  row_decoded_column integerGrams directData pair1275 pair1992 1992 pair_query1992.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1275 pair1992 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1275 pair1992 22 54 43 57 0 0 0 0 0 pair_query1275.permutations pair_query1992.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1275 pair1992 1275 1992 81 2 5 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1275 pair_query1992 holo_map081 holo_dim2 holo_nums2 entry_holo2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    22 43 57 54 3 2 7 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1517 ordered_query3873 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 57 43 54 82 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1531 ordered_query2935 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 43 57 22 82 3 15 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3661 ordered_query3841
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 57 43 22 3 2 21 16 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3675 ordered_query2903 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )) scalar065_10)

theorem coefficient_1276_0782 :
    rowColumnCheck integerGrams directData pair1276 782 = true :=
  row_decoded_column integerGrams directData pair1276 pair0782 782 pair_query0782.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1276 pair0782 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1276 pair0782 22 55 12 56 0 0 0 0 0 pair_query1276.permutations pair_query0782.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1276 pair0782 1276 782 113 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1276 pair_query0782 holo_map113 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    12 56 55 2 1 16 38 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query3807 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 56 12 55 115 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1530 ordered_query0859 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 12 56 22 115 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3697 ordered_query3774 mixed_map115
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 56 12 22 2 1 28 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3741
    ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1126 (by decide +kernel) )) scalar065_10)

theorem coefficient_1276_1276 :
    rowColumnCheck integerGrams directData pair1276 1276 = true :=
  row_decoded_column integerGrams directData pair1276 pair1276 1276 pair_query1276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1276 pair1276 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1276
    pair1276 22 55 22 55 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1276.permutations pair_query1276.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1276 pair1276 1276 1276 113 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1276 pair_query1276 holo_map113
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 55 55 0 0 22 55 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1529 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 55
    22 55 113 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1529 ordered_query1529 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 22 55 22 113 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query3707 ordered_query3707 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 55 22 22 0 0 55 22 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3740 ordered_query1496 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3707 (by decide +kernel) )) scalar056_13)

theorem coefficient_1276_1562 :
    rowColumnCheck integerGrams directData pair1276 1562 = true :=
  row_decoded_column integerGrams directData pair1276 pair1562 1562 pair_query1562.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1276 pair1562 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1276
    pair1562 22 55 29 54 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1276.permutations pair_query1562.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1276 pair1562 1276 1562 113 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1276 pair_query1562
    holo_map113 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 29 54 55 32 1 36 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1503 ordered_query3673 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1478 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 54 29 55 81 2 5 6 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1528 ordered_query1998 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 29 54 22 81 2 15 14 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3714 ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    54 29 22 32 1 28 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3739 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1146 (by decide +kernel) )) scalar036_01)

theorem coefficient_1276_1598 :
    rowColumnCheck integerGrams directData pair1276 1598 = true :=
  row_decoded_column integerGrams directData pair1276 pair1598 1598 pair_query1598.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1276 pair1598 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1276 pair1598 22 55 30 53 0 0 0 0 0 pair_query1276.permutations pair_query1598.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1276 pair1598 1276 1598 113 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1276 pair_query1598 holo_map113 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    30 53 55 98 2 21 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1504 ordered_query3606 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0594 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 53 30 55 19 2 7 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1527 ordered_query2065 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 30 53 22 19 2 18 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3715 ordered_query3573
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 53 30 22 98 2 15 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3738 ordered_query2032 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0444 (by decide +kernel) )) scalar065_10)

theorem coefficient_1276_1735 :
    rowColumnCheck integerGrams directData pair1276 1735 = true :=
  row_decoded_column integerGrams directData pair1276 pair1735 1735 pair_query1735.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1276 pair1735 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1276
    pair1735 22 55 34 52 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1276.permutations pair_query1735.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1276 pair1735 1276 1735 113 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1276 pair_query1735
    holo_map113 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 34 52 55 102 2 23 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1508 ordered_query3539 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    52 34 55 23 3 4 6 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1526 ordered_query2333 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 34 52 22 23 3 12 9 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3719
    ordered_query3506 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 52 34 22 102 2 15 26 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3737 ordered_query2300 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0446
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1276_1766 :
    rowColumnCheck integerGrams directData pair1276 1766 = true :=
  row_decoded_column integerGrams directData pair1276 pair1766 1766 pair_query1766.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1276 pair1766 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1276 pair1766 22 55 35 51 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1276.permutations
    pair_query1766.permutations (row_hnum_of_cached_queries integerGrams directData pair1276 pair1766 1276 1766 113 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1276
    pair_query1766 holo_map113 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 35 51 55 38 2 23 6 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1509 ordered_query3472 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0650 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    51 35 55 87 3 4 6 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1525 ordered_query2400 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 35 51 22 87 3 12 9 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3720
    ordered_query3439 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0225 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 51 35 22 38 2 15 26 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3736 ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0446
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1276_1793 :
    rowColumnCheck integerGrams directData pair1276 1793 = true :=
  row_decoded_column integerGrams directData pair1276 pair1793 1793 pair_query1793.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1276 pair1793 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1276 pair1793 22 55 36 47 0 0 0 0 0 pair_query1276.permutations pair_query1793.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1276 pair1793 1276 1793 113 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1276 pair_query1793 holo_map113 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    36 47 55 34 1 26 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1510 ordered_query3204 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 47 36 55 83 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1521 ordered_query2467 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 36 47 22 83 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3721 ordered_query3171 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 47 36 22 34 1 18 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3732 ordered_query2434
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0756 (by decide +kernel) )) scalar065_10)

theorem coefficient_1276_2001 :
    rowColumnCheck integerGrams directData pair1276 2001 = true :=
  row_decoded_column integerGrams directData pair1276 pair2001 2001 pair_query2001.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1276 pair2001 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1276 pair2001 22 55 43 66 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1276.permutations
    pair_query2001.permutations (row_hnum_of_cached_queries integerGrams directData pair1276 pair2001 1276 2001 113 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1276
    pair_query2001 holo_map113 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 43 66 55 3 2 7 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1517 ordered_query4477 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0223 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 66 43 55 114 3 5 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1540 ordered_query2936 First066Data.first066_mixed_map114
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 43 66 22 114 3 15 13 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3728 ordered_query4444 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 55 66 43 22 3 2 22 16 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3751 ordered_query2903
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) )) scalar056_02)

theorem coefficient_1276_2064 :
    rowColumnCheck integerGrams directData pair1276 2064 = true :=
  row_decoded_column integerGrams directData pair1276 pair2064 2064 pair_query2064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1276 pair2064 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1276
    pair2064 22 55 46 63 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1276.permutations pair_query2064.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1276 pair2064 1276 2064 113 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1276 pair_query2064
    holo_map113 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 46 63 55 99 3 5 16 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query1520 ordered_query4276 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    63 46 55 18 2 7 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1537 ordered_query3137 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 46 63 22 18 2 22 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3731 ordered_query4243 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 63 46 22 99 3 15 13 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3748 ordered_query3104 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_05)

theorem coefficient_1277_0781 :
    rowColumnCheck integerGrams directData pair1277 781 = true :=
  row_decoded_column integerGrams directData pair1277 pair0781 781 pair_query0781.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1277 pair0781 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1277 pair0781 22 56 12 55 0 0 0 0 0 pair_query1277.permutations pair_query0781.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1277 pair0781 1277 781 115 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1277 pair_query0781 holo_map115 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    12 55 56 2 1 16 28 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1486 ordered_query3741 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0668 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 55 12 56 113 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1529 ordered_query0860 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 12 55 22 113 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3764 ordered_query3707
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 55 12 22 2 1 38 6 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3807 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1526 (by decide +kernel) )) scalar065_10)

theorem coefficient_1277_1277 :
    rowColumnCheck integerGrams directData pair1277 1277 = true :=
  row_decoded_column integerGrams directData pair1277 pair1277 1277 pair_query1277.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1277 pair1277 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1277
    pair1277 22 56 22 56 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1277.permutations pair_query1277.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1277 pair1277 1277 1277 115 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1277 pair_query1277 holo_map115
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 56 56 0 0 22 56 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query3808 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 56
    22 56 115 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1530 ordered_query1530 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 22 56 22 115 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3774
    ordered_query3774 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 56 22 22 0 0 56 22 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3808 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3774 (by decide +kernel) )) scalar056_13)

theorem coefficient_1277_1318 :
    rowColumnCheck integerGrams directData pair1277 1318 = true :=
  row_decoded_column integerGrams directData pair1277 pair1318 1318 pair_query1318.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1277 pair1318 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1277 pair1318 22 56 23 53 0 0 0 0 0 pair_query1277.permutations pair_query1318.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1277 pair1318 1277 1318 115 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1277 pair_query1318 holo_map115 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    23 53 56 96 2 25 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1497 ordered_query3607 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 53 23 56 19 2 7 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1527 ordered_query1597 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 23 53 22 19 2 19 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3775 ordered_query3573
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 53 23 22 96 2 15 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3805 ordered_query1563 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) )) scalar065_10)

theorem coefficient_1277_1483 :
    rowColumnCheck integerGrams directData pair1277 1483 = true :=
  row_decoded_column integerGrams directData pair1277 pair1483 1483 pair_query1483.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1277 pair1483 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1277 pair1483 22 56 27 52 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1277.permutations
    pair_query1483.permutations (row_hnum_of_cached_queries integerGrams directData pair1277 pair1483 1277 1483 115 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1277
    pair_query1483 holo_map115 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 27 52 56 100 2 27 6 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1501 ordered_query3540 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 52 27 56 23 3 4 5 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1526 ordered_query1865 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 27 52 22 23 3 13 9 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3779 ordered_query3506 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56
    52 27 22 100 2 15 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3804 ordered_query1831 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0442 (by decide +kernel) )) scalar056_02)

theorem coefficient_1277_1521 :
    rowColumnCheck integerGrams directData pair1277 1521 = true :=
  row_decoded_column integerGrams directData pair1277 pair1521 1521 pair_query1521.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1277 pair1521 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1277
    pair1521 22 56 28 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1277.permutations pair_query1521.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1277 pair1521 1277 1521 115 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1277 pair_query1521
    holo_map115 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 28 51 56 36 2 27 6 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1502 ordered_query3473 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0762 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 51 28 56 87 3 4 5 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1525 ordered_query1932 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 28 51 22 87 3 13 9 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3780 ordered_query3439 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0243 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56
    51 28 22 36 2 15 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3803 ordered_query1898 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0442 (by decide +kernel) )) scalar056_06)

theorem coefficient_1277_1555 :
    rowColumnCheck integerGrams directData pair1277 1555 = true :=
  row_decoded_column integerGrams directData pair1277 pair1555 1555 pair_query1555.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1277 pair1555 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1277 pair1555 22 56 29 47 0 0 0 0 0 pair_query1277.permutations pair_query1555.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1277 pair1555 1277 1555 115 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1277 pair_query1555 holo_map115 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    29 47 56 32 1 36 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query3205 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1448 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 47 29 56 83 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1521 ordered_query1999 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 29 47 22 83 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3781 ordered_query3171 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 47 29 22 32 1 18 26 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3799 ordered_query1965
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0746 (by decide +kernel) )) scalar065_10)

theorem coefficient_1277_1800 :
    rowColumnCheck integerGrams directData pair1277 1800 = true :=
  row_decoded_column integerGrams directData pair1277 pair1800 1800 pair_query1800.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1277 pair1800 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1277
    pair1800 22 56 36 54 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1277.permutations pair_query1800.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1277 pair1800 1277 1800 115 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1277 pair_query1800
    holo_map115 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 36 54 56 34 1 26 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1510 ordered_query3674 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1068 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 54 36 56 81 2 5 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1528 ordered_query2468 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 36 54 22 81 2 16 14 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3788 ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0462 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56
    54 36 22 34 1 38 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3806 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1556 (by decide +kernel) )) scalar036_01)

theorem coefficient_1277_2000 :
    rowColumnCheck integerGrams directData pair1277 2000 = true :=
  row_decoded_column integerGrams directData pair1277 pair2000 2000 pair_query2000.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1277 pair2000 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1277
    pair2000 22 56 43 65 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1277.permutations pair_query2000.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1277 pair2000 1277 2000 115 3 5 7 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1277 pair_query2000
    holo_map115 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 43 65 56 3 2 7 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1517 ordered_query4411 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 65
    43 56 112 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1539 ordered_query2937 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 43 65 22 112 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3795 ordered_query4377 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 65 43 22 3 2 23 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3817 ordered_query2903 First066Data.first066_mixed_map003
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0660 (by decide +kernel) )) scalar056_06)

theorem coefficient_1277_2043 :
    rowColumnCheck integerGrams directData pair1277 2043 = true :=
  row_decoded_column integerGrams directData pair1277 pair2043 2043 pair_query2043.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1277 pair2043 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1277 pair2043 22 56 45 63 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1277.permutations
    pair_query2043.permutations (row_hnum_of_cached_queries integerGrams directData pair1277 pair2043 1277 2043 115 3 5 8 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1277
    pair_query2043 holo_map115 holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 45 63 56 97 3 6 16 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query1519 ordered_query4277 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 63 45 56 18 2 7 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1537 ordered_query3071 First066Data.first066_mixed_map018
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 45 63 22 18 2 23 16 28 (-1) 1 2556943669287072203584182165
    (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3797 ordered_query4243 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0660 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 63 45 22 97 3 15 12 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3815 ordered_query3037
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_01)

theorem coefficient_1278_0790 :
    rowColumnCheck integerGrams directData pair1278 790 = true :=
  row_decoded_column integerGrams directData pair1278 pair0790 790 pair_query0790.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1278 pair0790 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1278
    pair0790 22 57 12 64 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1278.permutations pair_query0790.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1278 pair0790 1278 790 82 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1278 pair_query0790 holo_map082
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 12 64 57 2 1 16 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1486 ordered_query4345 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0659 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 64
    12 57 80 2 5 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1538 ordered_query0861 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 12 64 22 80 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510
    IntegerQuarticData.mixed2 ordered_query3831 ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 57 64 12 22 2 1 9 6 40 1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3883 ordered_query0826 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0366 (by decide +kernel) )) scalar036_02)

theorem coefficient_1278_0999 :
    rowColumnCheck integerGrams directData pair1278 999 = true :=
  row_decoded_column integerGrams directData pair1278 pair0999 999 pair_query0999.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1278 pair0999 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1278
    pair0999 22 57 16 63 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1278.permutations pair_query0999.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1278 pair0999 1278 999 82 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1278 pair_query0999 holo_map082
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 16 63 57 64 1 14 19 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1490 ordered_query4278 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0579 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 63 16 57 18 2 7 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1537 ordered_query1129 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 16 63 22 18 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3835
    ordered_query4243 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 63 16 22 64 1 9 4 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3882 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0364
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1278_1192 :
    rowColumnCheck integerGrams directData pair1278 1192 = true :=
  row_decoded_column integerGrams directData pair1278 pair1192 1192 pair_query1192.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1278 pair1192 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1278 pair1192 22 57 20 62 0 0 0 0 0 pair_query1278.permutations pair_query1192.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1278 pair1192 1278 1192 82 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1278 pair_query1192 holo_map082 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    20 62 57 68 1 34 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1494 ordered_query4211 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1379 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 62 20 57 22 3 4 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1536 ordered_query1397 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 20 62 22 22 3 7 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3839 ordered_query4176
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 62 20 22 68 1 9 24 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3881 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_1278_1237 :
    rowColumnCheck integerGrams directData pair1278 1237 = true :=
  row_decoded_column integerGrams directData pair1278 pair1237 1237 pair_query1237.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1278 pair1237 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1278 pair1237 22 57 21 61 0 0 0 0 0 pair_query1278.permutations pair_query1237.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1278 pair1237 1278 1237 82 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1278 pair_query1237 holo_map082 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    21 61 57 4 1 34 19 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query4144 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1379 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 61 21 57 86 3 4 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1535 ordered_query1464 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 21 61 22 86 3 7 9 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3840 ordered_query4109
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0135 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 61 21 22 4 1 9 24 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3880 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0384 (by decide +kernel) )) scalar065_10)

theorem coefficient_1278_1278 :
    rowColumnCheck integerGrams directData pair1278 1278 = true :=
  row_decoded_column integerGrams directData pair1278 pair1278 1278 pair_query1278.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1278 pair1278 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1278 pair1278 22 57 22 57 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1278.permutations
    pair_query1278.permutations (row_hnum_of_cached_queries integerGrams directData pair1278 pair1278 1278 1278 82 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1278
    pair_query1278 holo_map082 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 57 57 0 0 22 57 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1496 ordered_query3876 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1531 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 57 22 57 82 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1531 ordered_query1531 First066Data.first066_mixed_map082
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 22 57 22 82 3 7 7 18 1 1 64682748180780454786809397650
    64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query3841 ordered_query3841 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 57 57 22 22 0 0 57 22 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3876 ordered_query1496
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3841 (by decide +kernel) )) scalar036_03)

theorem coefficient_1278_1574 :
    rowColumnCheck integerGrams directData pair1278 1574 = true :=
  row_decoded_column integerGrams directData pair1278 pair1574 1574 pair_query1574.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1278 pair1574 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1278 pair1574 22 57 29 66 0 0 0 0 0 pair_query1278.permutations pair_query1574.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1278 pair1574 1278 1574 82 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1278 pair_query1574 holo_map082 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 29
    66 57 32 1 36 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1503 ordered_query4479 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1459 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 66 29 57 114 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1540 ordered_query2000 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 29 66 22 114 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3848 ordered_query4444
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 66 29 22 32 1 9 26 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3885 ordered_query1965 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0386 (by decide +kernel) )) scalar065_10)

theorem coefficient_1278_1811 :
    rowColumnCheck integerGrams directData pair1278 1811 = true :=
  row_decoded_column integerGrams directData pair1278 pair1811 1811 pair_query1811.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1278 pair1811 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1278 pair1811 22 57 36 65 0 0 0 0 0 pair_query1278.permutations pair_query1811.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1278 pair1811 1278 1811 82 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1278 pair_query1811 holo_map082 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 36
    65 57 34 1 26 19 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1510 ordered_query4412 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1059 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 65 36 57 112 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1539 ordered_query2469 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 36 65 22 112 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3855 ordered_query4377
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 65 36 22 34 1 9 36 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3884 ordered_query2434 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0396 (by decide +kernel) )) scalar065_10)

theorem coefficient_1278_1989 :
    rowColumnCheck integerGrams directData pair1278 1989 = true :=
  row_decoded_column integerGrams directData pair1278 pair1989 1989 pair_query1989.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1278 pair1989 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1278 pair1989 22 57 43 54 0 0 0 0 0 pair_query1278.permutations pair_query1989.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1278 pair1989 1278 1989 82 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1278 pair_query1989 holo_map082 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    43 54 57 3 2 7 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1517 ordered_query3675 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 54 43 57 81 2 5 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1528 ordered_query2938 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0161 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 43 54 22 81 2 24 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3862 ordered_query3640 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 54 43 22 3 2 24 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3873 ordered_query2903
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) )) scalar065_10)

theorem coefficient_1278_2011 :
    rowColumnCheck integerGrams directData pair1278 2011 = true :=
  row_decoded_column integerGrams directData pair1278 pair2011 2011 pair_query2011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1278 pair2011 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1278 pair2011 22 57 44 53 0 0 0 0 0 pair_query1278.permutations pair_query2011.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1278 pair2011 1278 2011 82 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1278 pair_query2011 holo_map082 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    44 53 57 65 2 5 21 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1518 ordered_query3608 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0161 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 53 44 57 19 2 7 21 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1527 ordered_query3005 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 44 53 22 19 2 24 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3863 ordered_query3573
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0688 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 57 53 44 22 65 2 24 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3872 ordered_query2970 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0686 (by decide +kernel) )) scalar065_10)

theorem coefficient_1279_0844 :
    rowColumnCheck integerGrams directData pair1279 844 = true :=
  row_decoded_column integerGrams directData pair1279 pair0844 844 pair_query0844.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1279 pair0844 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1279
    pair0844 22 58 13 64 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1279.permutations pair_query0844.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1279 pair0844 1279 844 90 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1279 pair_query0844 holo_map090
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 13 64 58 10 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1487 ordered_query4346 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 64 13 58 80 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1538 ordered_query0929 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 13 64 22 80 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3899
    ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 64 13 22 10 2 7 4 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3950 ordered_query0893 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0200
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1279_1049 :
    rowColumnCheck integerGrams directData pair1279 1049 = true :=
  row_decoded_column integerGrams directData pair1279 pair1049 1049 pair_query1049.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1279 pair1049 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1279
    pair1049 22 58 17 63 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1279.permutations pair_query1049.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1279 pair1049 1279 1049 90 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1279 pair_query1049 holo_map090
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 17 63 58 72 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1491 ordered_query4279 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 63 17 58 18 2 7 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1537 ordered_query1197 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 17 63 22 18 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3903
    ordered_query4243 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 63 17 22 72 2 7 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3949 ordered_query1161 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1279_1279 :
    rowColumnCheck integerGrams directData pair1279 1279 = true :=
  row_decoded_column integerGrams directData pair1279 pair1279 1279 pair_query1279.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1279 pair1279 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1279
    pair1279 22 58 22 58 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1279.permutations pair_query1279.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1279 pair1279 1279 1279 90 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1279 pair_query1279 holo_map090
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 58 58 0 0 22 58 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query3944 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1532 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 58
    22 58 90 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1532 ordered_query1532 mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 22 58 22 90 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3908
    ordered_query3908 mixed_map090 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 58 58 22 22 0 0 58 22 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3944 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3908 (by decide +kernel) )) scalar036_04)

theorem coefficient_1280_0897 :
    rowColumnCheck integerGrams directData pair1280 897 = true :=
  row_decoded_column integerGrams directData pair1280 pair0897 897 pair_query0897.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1280 pair0897 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1280
    pair0897 22 59 14 64 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1280.permutations pair_query0897.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1280 pair0897 1280 897 218 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1280 pair_query0897 holo_map218
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 14 64 59 138 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1488 ordered_query4347 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 64 14 59 80 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1538 ordered_query0997 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 14 64 22 80 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3967
    ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 64 14 22 138 2 7 4 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4017 ordered_query0960 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0200
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1280_1098 :
    rowColumnCheck integerGrams directData pair1280 1098 = true :=
  row_decoded_column integerGrams directData pair1280 pair1098 1098 pair_query1098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1280 pair1098 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1280
    pair1098 22 59 18 63 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1280.permutations pair_query1098.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1280 pair1098 1280 1098 218 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1280 pair_query1098 holo_map218
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 18 63 59 200 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1492 ordered_query4280 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 63 18 59 18 2 7 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1537 ordered_query1265 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 18 63 22 18 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3971
    ordered_query4243 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 63 18 22 200 2 7 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4016 ordered_query1228 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1280_1280 :
    rowColumnCheck integerGrams directData pair1280 1280 = true :=
  row_decoded_column integerGrams directData pair1280 pair1280 1280 pair_query1280.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1280 pair1280 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1280
    pair1280 22 59 22 59 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1280.permutations pair_query1280.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1280 pair1280 1280 1280 218 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1280 pair_query1280 holo_map218
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 59 59 0 0 22 59 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query4012 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1533 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 59
    22 59 218 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1533 ordered_query1533 mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 22 59 22 218 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3975
    ordered_query3975 mixed_map218 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 59 59 22 22 0 0 59 22 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4012 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3975 (by decide +kernel) )) scalar036_04)

theorem coefficient_1281_0949 :
    rowColumnCheck integerGrams directData pair1281 949 = true :=
  row_decoded_column integerGrams directData pair1281 pair0949 949 pair_query0949.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1281 pair0949 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1281
    pair0949 22 60 15 64 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1281.permutations pair_query0949.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1281 pair0949 1281 949 210 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1281 pair_query0949 holo_map210
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 15 64 60 130 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1489 ordered_query4348 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 64 15 60 80 2 5 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1538 ordered_query1065 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 15 64 22 80 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4035
    ordered_query4310 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 64 15 22 130 2 7 4 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4084 ordered_query1027 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0200
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1281_1146 :
    rowColumnCheck integerGrams directData pair1281 1146 = true :=
  row_decoded_column integerGrams directData pair1281 pair1146 1146 pair_query1146.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1281 pair1146 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1281
    pair1146 22 60 19 63 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1281.permutations pair_query1146.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1281 pair1146 1281 1146 210 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1281 pair_query1146 holo_map210
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 19 63 60 192 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1493 ordered_query4281 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 63 19 60 18 2 7 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1537 ordered_query1333 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 19 63 22 18 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4039
    ordered_query4243 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 63 19 22 192 2 7 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query4083 ordered_query1295 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0198
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1281_1281 :
    rowColumnCheck integerGrams directData pair1281 1281 = true :=
  row_decoded_column integerGrams directData pair1281 pair1281 1281 pair_query1281.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1281 pair1281 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1281
    pair1281 22 60 22 60 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1281.permutations pair_query1281.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1281 pair1281 1281 1281 210 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1281 pair_query1281 holo_map210
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 60 60 0 0 22 60 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query4080 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1534 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 60
    22 60 210 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1534 ordered_query1534 mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 22 60 22 210 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query4042
    ordered_query4042 mixed_map210 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 60 60 22 22 0 0 60 22 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query4080 ordered_query1496 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_4042 (by decide +kernel) )) scalar036_04)

theorem coefficient_1282_0564 :
    rowColumnCheck integerGrams directData pair1282 564 = true :=
  row_decoded_column integerGrams directData pair1282 pair0564 564 pair_query0564.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1282 pair0564 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1282 pair0564 22 61 8 64 0 0 0 0 0 pair_query1282.permutations pair_query0564.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1282 pair0564 1282 564 86 3 4 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1282 pair_query0564 holo_map086 holo_dim3 holo_nums3 entry_holo3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 8
    64 61 6 2 19 16 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1482 ordered_query4349 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 22 64 8 61 80 2 5 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1538 ordered_query0597 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 8 64 22 80 2 19 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query4095 ordered_query4310 First066Data.first066_mixed_map080
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 64 8 22 6 2 7 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query4151
    ordered_query0558 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0204 (by decide +kernel) )) scalar065_10)

theorem coefficient_1282_0998 :
    rowColumnCheck integerGrams directData pair1282 998 = true :=
  row_decoded_column integerGrams directData pair1282 pair0998 998 pair_query0998.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1282 pair0998 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1282 pair0998 22 61 16 62 0 0 0 0 0 pair_query1282.permutations pair_query0998.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1282 pair0998 1282 998 86 3 4 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1282 pair_query0998 holo_map086 holo_dim3 holo_nums3 entry_holo3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    16 62 61 64 1 14 29 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1490 ordered_query4215 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0589 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 62 16 61 22 3 4 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1536 ordered_query1133 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 16 62 22 22 3 8 9 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query4103 ordered_query4176
    First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 62 16 22 64 1 39 4 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query4149 ordered_query1094 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1564 (by decide +kernel) )) scalar065_10)

theorem coefficient_1282_1193 :
    rowColumnCheck integerGrams directData pair1282 1193 = true :=
  row_decoded_column integerGrams directData pair1282 pair1193 1193 pair_query1193.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1282 pair1193 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1282
    pair1193 22 61 20 63 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1282.permutations pair_query1193.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1282 pair1193 1282 1193 86 3 4 3 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1282 pair_query1193
    holo_map086 holo_dim3 holo_nums3 entry_holo3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 20 63 61 68 1 34 39 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1494 ordered_query4282 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1399 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    63 20 61 18 2 7 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1537 ordered_query1401 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 20 63 22 18 2 14 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query4107 ordered_query4243 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0408 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 63 20 22 68 1 29 24 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query4150 ordered_query1362 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1184 (by decide +kernel) )) scalar036_01)

theorem coefficient_1282_1233 :
    rowColumnCheck integerGrams directData pair1282 1233 = true :=
  row_decoded_column integerGrams directData pair1282 pair1233 1233 pair_query1233.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1282 pair1233 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1282 pair1233 22 61 21 57 0 0 0 0 0 pair_query1282.permutations pair_query1233.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1282 pair1233 1282 1233 86 3 4 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1282 pair_query1233 holo_map086 holo_dim3 holo_nums3 entry_holo3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    21 57 61 4 1 34 9 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1495 ordered_query3880 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1369 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 22 57 21 61 82 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1531 ordered_query1468 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 21 57 22 82 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query4108 ordered_query3841
    First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 57 21 22 4 1 19 24 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query4144 ordered_query1429 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0784 (by decide +kernel) )) scalar065_10)

theorem coefficient_1282_1282 :
    rowColumnCheck integerGrams directData pair1282 1282 = true :=
  row_decoded_column integerGrams directData pair1282 pair1282 1282 pair_query1282.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1282 pair1282 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1282
    pair1282 22 61 22 61 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1282.permutations pair_query1282.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1282 pair1282 1282 1282 86 3 4 4 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1282 pair_query1282 holo_map086
    holo_dim3 holo_nums3 entry_holo3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 22 61 61 0 0 22 61 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1496 ordered_query4148 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 61
    22 61 86 3 4 4 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1535 ordered_query1535 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 22 61 22 86 3 9 9 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query4109 ordered_query4109 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0171 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 61 22 22 0 0 61 22 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query4148 ordered_query1496 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_4109 (by decide +kernel) )) scalar056_13)

theorem coefficient_1282_1536 :
    rowColumnCheck integerGrams directData pair1282 1536 = true :=
  row_decoded_column integerGrams directData pair1282 pair1536 1536 pair_query1536.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1282 pair1536 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1282
    pair1536 22 61 28 66 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1282.permutations pair_query1536.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1282 pair1536 1282 1536 86 3 4 5 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1282 pair_query1536 holo_map086
    holo_dim3 holo_nums3 entry_holo3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 28 66 61 36 2 27 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1502 ordered_query4483 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0772 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 66
    28 61 114 3 5 3 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1540 ordered_query1937 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 28 66 22 114 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query4115 ordered_query4444 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 66 28 22 36 2 7 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query4153 ordered_query1898 First066Data.first066_mixed_map036
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0218 (by decide +kernel) )) scalar056_06)

theorem coefficient_1282_1780 :
    rowColumnCheck integerGrams directData pair1282 1780 = true :=
  row_decoded_column integerGrams directData pair1282 pair1780 1780 pair_query1780.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1282 pair1780 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1282 pair1780 22 61 35 65 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1282.permutations
    pair_query1780.permutations (row_hnum_of_cached_queries integerGrams directData pair1282 pair1780 1282 1780 86 3 4 6 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1282
    pair_query1780 holo_map086 holo_dim3 holo_nums3 entry_holo3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22 35 65 61 38 2 23 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1509 ordered_query4416 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0660 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 22
    65 35 61 112 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1539 ordered_query2406 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 61 35 65 22 112 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query4122 ordered_query4377 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 61 65 35 22 38 2 7 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query4152 ordered_query2367 mixed_map038 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0222 (by decide +kernel) )) scalar056_02)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
