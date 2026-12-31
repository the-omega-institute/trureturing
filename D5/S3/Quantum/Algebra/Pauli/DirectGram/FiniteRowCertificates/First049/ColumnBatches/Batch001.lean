/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049/ColumnBatches/Batch001.coefficient_2109_0627
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_2109_0627 :
    rowColumnCheck integerGrams directData pair2109 627 = true :=
  row_decoded_column integerGrams directData pair2109 pair0627 627 pair_query0627.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair0627 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2109 pair0627 49 51 10 12 0 0 0 0 0 pair_query2109.permutations pair_query0627.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2109 pair0627 2109 627 140 2 6 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2109 pair_query0627 holo_map140 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    10 12 51 85 2 12 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3293 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 12 10 51 217 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3295 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 10 12 49 217 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3427 ordered_query0853 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 10 49 85 2 18 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query0719 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )) scalar065_10)

theorem coefficient_2109_0684 :
    rowColumnCheck integerGrams directData pair2109 684 = true :=
  row_decoded_column integerGrams directData pair2109 pair0684 684 pair_query0684.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair0684 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2109 pair0684 49 51 11 13 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2109.permutations
    pair_query0684.permutations (row_hnum_of_cached_queries integerGrams directData pair2109 pair0684 2109 684 140 2 6 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2109
    pair_query0684 holo_map140 holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 11 13 51 93 3 9 6 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3294 ordered_query0922 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    13 11 51 209 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3296 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 13 49 209 3 13 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3428 ordered_query0920 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    13 11 49 93 3 12 4 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3430 ordered_query0786 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0220 (by decide +kernel) )) scalar063_02)

theorem coefficient_2109_1055 :
    rowColumnCheck integerGrams directData pair2109 1055 = true :=
  row_decoded_column integerGrams directData pair2109 pair1055 1055 pair_query1055.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair1055 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2109 pair1055 49 51 18 20 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2109.permutations
    pair_query1055.permutations (row_hnum_of_cached_queries integerGrams directData pair2109 pair1055 2109 1055 140 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2109
    pair_query1055 holo_map140 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 18 20 51 19 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3301 ordered_query1391 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 20 18 51 159 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3303 ordered_query1257 mixed_map159 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 18 20 49 159 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3435 ordered_query1389 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    20 18 49 19 2 14 3 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3437 ordered_query1255 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0395 (by decide +kernel) )) scalar063_05)

theorem coefficient_2109_1377 :
    rowColumnCheck integerGrams directData pair2109 1377 = true :=
  row_decoded_column integerGrams directData pair2109 pair1377 1377 pair_query1377.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair1377 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2109 pair1377 49 51 25 27 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2109.permutations
    pair_query1377.permutations (row_hnum_of_cached_queries integerGrams directData pair2109 pair1377 2109 1377 140 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2109
    pair_query1377 holo_map140 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 25 27 51 51 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3308 ordered_query1860 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 27 25 51 191 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3310 ordered_query1726 mixed_map191 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 25 27 49 191 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3442 ordered_query1858 mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    27 25 49 51 2 14 3 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3444 ordered_query1724 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0395 (by decide +kernel) )) scalar063_05)

theorem coefficient_2109_1650 :
    rowColumnCheck integerGrams directData pair2109 1650 = true :=
  row_decoded_column integerGrams directData pair2109 pair1650 1650 pair_query1650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair1650 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2109 pair1650 49 51 32 34 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2109.permutations
    pair_query1650.permutations (row_hnum_of_cached_queries integerGrams directData pair2109 pair1650 2109 1650 140 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2109
    pair_query1650 holo_map140 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 32 34 51 49 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3315 ordered_query2329 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 34 32 51 189 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3317 ordered_query2195 mixed_map189 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 32 34 49 189 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3449 ordered_query2327 mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    34 32 49 49 2 14 3 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3451 ordered_query2193 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0395 (by decide +kernel) )) scalar063_05)

theorem coefficient_2109_1874 :
    rowColumnCheck integerGrams directData pair2109 1874 = true :=
  row_decoded_column integerGrams directData pair2109 pair1874 1874 pair_query1874.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair1874 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2109 pair1874 49 51 39 41 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2109.permutations
    pair_query1874.permutations (row_hnum_of_cached_queries integerGrams directData pair2109 pair1874 2109 1874 140 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2109
    pair_query1874 holo_map140 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 41 51 16 1 22 34 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3322 ordered_query2798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0914 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 41 39 51 156 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3324 ordered_query2664 mixed_map156
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 39 41 49 156 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3456 ordered_query2796 mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 41 39 49 16 1 24 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3458 ordered_query2662
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0992 (by decide +kernel) )) scalar063_00)

theorem coefficient_2109_2109 :
    rowColumnCheck integerGrams directData pair2109 2109 = true :=
  row_decoded_column integerGrams directData pair2109 pair2109 2109 pair_query2109.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair2109 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2109
    pair2109 49 51 49 51 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2109.permutations pair_query2109.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2109 pair2109 2109 2109 140 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2109 pair_query2109 holo_map140
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 51 51 0 0 49 51 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3332 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 51
    49 51 140 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3334 ordered_query3334 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 49 51 49 140 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3466
    ordered_query3466 mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 51 49 49 0 0 51 49 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3468 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3466 (by decide +kernel) )) scalar063_06)

theorem coefficient_2109_2244 :
    rowColumnCheck integerGrams directData pair2109 2244 = true :=
  row_decoded_column integerGrams directData pair2109 pair2244 2244 pair_query2244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2109 pair2244 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2109 pair2244 49 51 59 61 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2109.permutations
    pair_query2244.permutations (row_hnum_of_cached_queries integerGrams directData pair2109 pair2244 2109 2244 140 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2109
    pair_query2244 holo_map140 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 61 51 1 1 22 34 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3342 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0914 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 61 59 51 141 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3344 ordered_query4004 mixed_map141 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 59 61 49 141 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3476 ordered_query4136 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    61 59 49 1 1 24 32 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3478 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0992 (by decide +kernel) )) scalar063_00)

theorem coefficient_2110_0010 :
    rowColumnCheck integerGrams directData pair2110 10 = true :=
  row_decoded_column integerGrams directData pair2110 pair0010 10 pair_query0010.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0010 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2110 pair0010 49 52 0 10 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2110.permutations
    pair_query0010.permutations (row_hnum_of_cached_queries integerGrams directData pair2110 pair0010 2110 10 204 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2110
    pair_query0010 holo_map204 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 0 10 52 153 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3283 ordered_query0722 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    10 0 52 85 2 12 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3293 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0336 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 10 49 85 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3484
    ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 10 0 49 153 2 12 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3494 ordered_query0049 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0336
    (by decide +kernel) )) scalar063_04)

theorem coefficient_2110_0077 :
    rowColumnCheck integerGrams directData pair2110 77 = true :=
  row_decoded_column integerGrams directData pair2110 pair0077 77 pair_query0077.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0077 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2110 pair0077 49 52 1 11 0 0 0 0 0 pair_query2110.permutations pair_query0077.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2110 pair0077 2110 77 204 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0077 holo_map204 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    1 11 52 145 2 18 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3284 ordered_query0789 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 11 1 52 93 3 9 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3294 ordered_query0119 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 1 11 49 93 3 11 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3485 ordered_query0786 mixed_map093 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 11 1 49 145 2 12 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3495 ordered_query0116 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_2110_0139 :
    rowColumnCheck integerGrams directData pair2110 139 = true :=
  row_decoded_column integerGrams directData pair2110 pair0139 139 pair_query0139.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0139 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2110 pair0139 49 52 2 8 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2110.permutations
    pair_query0139.permutations (row_hnum_of_cached_queries integerGrams directData pair2110 pair0139 2110 139 204 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2110
    pair_query0139 holo_map204 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 2 8 52 17 1 12 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3285 ordered_query0588 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0485 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 8 2 52 221 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3291 ordered_query0186 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 2 8 49 221 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3486 ordered_query0585 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    8 2 49 17 1 15 2 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3492 ordered_query0183 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0602 (by decide +kernel) )) scalar063_03)

theorem coefficient_2110_0204 :
    rowColumnCheck integerGrams directData pair2110 204 = true :=
  row_decoded_column integerGrams directData pair2110 pair0204 204 pair_query0204.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0204 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2110 pair0204 49 52 3 9 0 0 0 0 0 pair_query2110.permutations pair_query0204.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2110 pair0204 2110 204 204 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0204 holo_map204 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    3 9 52 25 2 18 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3286 ordered_query0655 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 9 3 52 213 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3292 ordered_query0253 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 3 9 49 213 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3487 ordered_query0652 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 9 3 49 25 2 12 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3493 ordered_query0250 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_2110_0272 :
    rowColumnCheck integerGrams directData pair2110 272 = true :=
  row_decoded_column integerGrams directData pair2110 pair0272 272 pair_query0272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0272 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2110 pair0272 49 52 4 14 0 0 0 0 0 pair_query2110.permutations pair_query0272.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2110 pair0272 2110 272 204 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0272 holo_map204 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    49 4 14 52 157 3 8 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3287 ordered_query0990 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 14 4 52 81 2 12 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3297 ordered_query0320 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0345 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 4 14 49 81 2 18 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3488 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 14 4 49 157 3 12 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3498 ordered_query0317 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2110_0335 :
    rowColumnCheck integerGrams directData pair2110 335 = true :=
  row_decoded_column integerGrams directData pair2110 pair0335 335 pair_query0335.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0335 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2110 pair0335 49 52 5 15 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2110.permutations
    pair_query0335.permutations (row_hnum_of_cached_queries integerGrams directData pair2110 pair0335 2110 335 204 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2110
    pair_query0335 holo_map204 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 5 15 52 149 3 9 6 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3288 ordered_query1057 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    15 5 52 89 3 9 6 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3298 ordered_query0387 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 5 15 49 89 3 12 4 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3489
    ordered_query1054 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 15 5 49 149 3 12 4 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3499 ordered_query0384 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220
    (by decide +kernel) )) scalar063_02)

theorem coefficient_2110_0393 :
    rowColumnCheck integerGrams directData pair2110 393 = true :=
  row_decoded_column integerGrams directData pair2110 pair0393 393 pair_query0393.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0393 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2110 pair0393 49 52 6 12 0 0 0 0 0 pair_query2110.permutations pair_query0393.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2110 pair0393 2110 393 204 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0393 holo_map204 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    49 6 12 52 21 2 12 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3289 ordered_query0856 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 12 6 52 217 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3295 ordered_query0454 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 6 12 49 217 3 12 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3490 ordered_query0853 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 12 6 49 21 2 18 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3496 ordered_query0451 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )) scalar065_10)

theorem coefficient_2110_0454 :
    rowColumnCheck integerGrams directData pair2110 454 = true :=
  row_decoded_column integerGrams directData pair2110 pair0454 454 pair_query0454.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair0454 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2110
    pair0454 49 52 7 13 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2110.permutations pair_query0454.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2110 pair0454 2110 454 204 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2110 pair_query0454 holo_map204
    holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 7 13 52 29 3 9 6 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3290 ordered_query0923 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 13 7 52 209 3 9 6 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3296 ordered_query0521 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 7 13 49 209 3 12 4 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3491 ordered_query0920
    mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 13 7 49 29 3 12 4 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3497 ordered_query0518 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) )) scalar063_01)

theorem coefficient_2110_1056 :
    rowColumnCheck integerGrams directData pair2110 1056 = true :=
  row_decoded_column integerGrams directData pair2110 pair1056 1056 pair_query1056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair1056 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2110 pair1056 49 52 18 21 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2110.permutations
    pair_query1056.permutations (row_hnum_of_cached_queries integerGrams directData pair2110 pair1056 2110 1056 204 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2110
    pair_query1056 holo_map204 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 18 21 52 19 2 12 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3301 ordered_query1459 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0342 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 21 18 52 223 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3304 ordered_query1258 mixed_map223 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 18 21 49 223 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3502 ordered_query1456 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    21 18 49 19 2 15 3 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3505 ordered_query1255 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0423 (by decide +kernel) )) scalar063_05)

theorem coefficient_2110_1378 :
    rowColumnCheck integerGrams directData pair2110 1378 = true :=
  row_decoded_column integerGrams directData pair2110 pair1378 1378 pair_query1378.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair1378 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2110 pair1378 49 52 25 28 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2110.permutations
    pair_query1378.permutations (row_hnum_of_cached_queries integerGrams directData pair2110 pair1378 2110 1378 204 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2110
    pair_query1378 holo_map204 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 25 28 52 51 2 12 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3308 ordered_query1928 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0342 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 28 25 52 255 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3311 ordered_query1727 mixed_map255 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 25 28 49 255 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3509 ordered_query1925 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    28 25 49 51 2 15 3 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3512 ordered_query1724 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0423 (by decide +kernel) )) scalar063_05)

theorem coefficient_2110_1651 :
    rowColumnCheck integerGrams directData pair2110 1651 = true :=
  row_decoded_column integerGrams directData pair2110 pair1651 1651 pair_query1651.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair1651 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2110 pair1651 49 52 32 35 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2110.permutations
    pair_query1651.permutations (row_hnum_of_cached_queries integerGrams directData pair2110 pair1651 2110 1651 204 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2110
    pair_query1651 holo_map204 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 32 35 52 49 2 12 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3315 ordered_query2397 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0342 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 35 32 52 253 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3318 ordered_query2196 mixed_map253 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 32 35 49 253 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3516 ordered_query2394 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    35 32 49 49 2 15 3 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3519 ordered_query2193 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0423 (by decide +kernel) )) scalar063_05)

theorem coefficient_2110_1875 :
    rowColumnCheck integerGrams directData pair2110 1875 = true :=
  row_decoded_column integerGrams directData pair2110 pair1875 1875 pair_query1875.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair1875 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2110 pair1875 49 52 39 42 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2110.permutations
    pair_query1875.permutations (row_hnum_of_cached_queries integerGrams directData pair2110 pair1875 2110 1875 204 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2110
    pair_query1875 holo_map204 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 42 52 16 1 22 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3322 ordered_query2866 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0915 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 42 39 52 220 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3325 ordered_query2665 mixed_map220
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 39 42 49 220 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3523 ordered_query2863 mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 52 42 39 49 16 1 25 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3526 ordered_query2662
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1032 (by decide +kernel) )) scalar063_00)

theorem coefficient_2110_2110 :
    rowColumnCheck integerGrams directData pair2110 2110 = true :=
  row_decoded_column integerGrams directData pair2110 pair2110 2110 pair_query2110.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair2110 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2110
    pair2110 49 52 49 52 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2110.permutations pair_query2110.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2110 pair2110 2110 2110 204 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2110 pair_query2110 holo_map204
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 52 52 0 0 49 52 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3332 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3335 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52
    49 52 204 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3335 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 52 49 204 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3533
    ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 52 49 49 0 0 52 49 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3536 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3533 (by decide +kernel) )) scalar063_06)

theorem coefficient_2110_2245 :
    rowColumnCheck integerGrams directData pair2110 2245 = true :=
  row_decoded_column integerGrams directData pair2110 pair2245 2245 pair_query2245.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2110 pair2245 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2110 pair2245 49 52 59 62 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2110.permutations
    pair_query2245.permutations (row_hnum_of_cached_queries integerGrams directData pair2110 pair2245 2110 2245 204 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2110
    pair_query2245 holo_map204 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 62 52 1 1 22 35 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3342 ordered_query4206 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0915 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 62 59 52 205 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3345 ordered_query4005 mixed_map205 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 59 62 49 205 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3543 ordered_query4203 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    62 59 49 1 1 25 32 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3546 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1032 (by decide +kernel) )) scalar063_00)

theorem coefficient_2111_0014 :
    rowColumnCheck integerGrams directData pair2111 14 = true :=
  row_decoded_column integerGrams directData pair2111 pair0014 14 pair_query0014.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0014 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2111 pair0014 49 53 0 14 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2111.permutations
    pair_query0014.permutations (row_hnum_of_cached_queries integerGrams directData pair2111 pair0014 2111 14 200 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2111
    pair_query0014 holo_map200 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 0 14 53 153 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3283 ordered_query0991 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    14 0 53 81 2 12 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3297 ordered_query0053 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0336 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 0 14 49 81 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query3551
    ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 14 0 49 153 2 13 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3565 ordered_query0049 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0364
    (by decide +kernel) )) scalar063_04)

theorem coefficient_2111_0081 :
    rowColumnCheck integerGrams directData pair2111 81 = true :=
  row_decoded_column integerGrams directData pair2111 pair0081 81 pair_query0081.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0081 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2111 pair0081 49 53 1 15 0 0 0 0 0 pair_query2111.permutations pair_query0081.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2111 pair0081 2111 81 200 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0081 holo_map200 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    1 15 53 145 2 18 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3284 ordered_query1058 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 15 1 53 89 3 9 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3298 ordered_query0120 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 1 15 49 89 3 11 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3552 ordered_query1054 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 15 1 49 145 2 13 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3566 ordered_query0116 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )) scalar065_10)

theorem coefficient_2111_0143 :
    rowColumnCheck integerGrams directData pair2111 143 = true :=
  row_decoded_column integerGrams directData pair2111 pair0143 143 pair_query0143.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0143 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2111 pair0143 49 53 2 12 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2111.permutations
    pair_query0143.permutations (row_hnum_of_cached_queries integerGrams directData pair2111 pair0143 2111 143 200 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2111
    pair_query0143 holo_map200 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 2 12 53 17 1 12 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3285 ordered_query0857 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0486 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 12 2 53 217 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3295 ordered_query0187 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 2 12 49 217 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3553 ordered_query0853 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    12 2 49 17 1 16 2 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3563 ordered_query0183 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0642 (by decide +kernel) )) scalar063_03)

theorem coefficient_2111_0208 :
    rowColumnCheck integerGrams directData pair2111 208 = true :=
  row_decoded_column integerGrams directData pair2111 pair0208 208 pair_query0208.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0208 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2111 pair0208 49 53 3 13 0 0 0 0 0 pair_query2111.permutations pair_query0208.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2111 pair0208 2111 208 200 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0208 holo_map200 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    3 13 53 25 2 18 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3286 ordered_query0924 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 13 3 53 209 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3296 ordered_query0254 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 3 13 49 209 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3554 ordered_query0920 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 13 3 49 25 2 13 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3564 ordered_query0250 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )) scalar065_10)

theorem coefficient_2111_0268 :
    rowColumnCheck integerGrams directData pair2111 268 = true :=
  row_decoded_column integerGrams directData pair2111 pair0268 268 pair_query0268.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0268 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2111 pair0268 49 53 4 10 0 0 0 0 0 pair_query2111.permutations pair_query0268.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2111 pair0268 2111 268 200 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0268 holo_map200 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    49 4 10 53 157 3 8 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3287 ordered_query0723 mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 10 4 53 85 2 12 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3293 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0344 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4 10 49 85 2 19 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3555 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 10 4 49 157 3 13 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3561 ordered_query0317 mixed_map157
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_2111_0331 :
    rowColumnCheck integerGrams directData pair2111 331 = true :=
  row_decoded_column integerGrams directData pair2111 pair0331 331 pair_query0331.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0331 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2111
    pair0331 49 53 5 11 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2111.permutations pair_query0331.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2111 pair0331 2111 331 200 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0331 holo_map200
    holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 5 11 53 149 3 9 5 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3288 ordered_query0790 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 11 5 53 93 3 9 5 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3294 ordered_query0388 mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 5 11 49 93 3 13 4 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3556 ordered_query0786
    mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 11 5 49 149 3 13 4 18 1 (-1) (-11852506673156797882089775920)
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3562 ordered_query0384 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) )) scalar063_01)

theorem coefficient_2111_0389 :
    rowColumnCheck integerGrams directData pair2111 389 = true :=
  row_decoded_column integerGrams directData pair2111 pair0389 389 pair_query0389.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0389 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2111 pair0389 49 53 6 8 0 0 0 0 0 pair_query2111.permutations pair_query0389.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2111 pair0389 2111 389 200 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2111 pair_query0389 holo_map200 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    49 6 8 53 21 2 12 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3289 ordered_query0589 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0344 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 8 6 53 221 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3291 ordered_query0455 mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 6 8 49 221 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3557 ordered_query0585 mixed_map221 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 8 6 49 21 2 19 3 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3559 ordered_query0451 mixed_map021
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) )) scalar065_10)

theorem coefficient_2111_0450 :
    rowColumnCheck integerGrams directData pair2111 450 = true :=
  row_decoded_column integerGrams directData pair2111 pair0450 450 pair_query0450.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair0450 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2111 pair0450 49 53 7 9 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2111.permutations
    pair_query0450.permutations (row_hnum_of_cached_queries integerGrams directData pair2111 pair0450 2111 450 200 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2111
    pair_query0450 holo_map200 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 7 9 53 29 3 9 5 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3290 ordered_query0656 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    9 7 53 213 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3292 ordered_query0522 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 7 9 49 213 3 13 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3558 ordered_query0652 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    9 7 49 29 3 13 4 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3560 ordered_query0518 mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0238 (by decide +kernel) )) scalar063_02)

theorem coefficient_2111_1057 :
    rowColumnCheck integerGrams directData pair2111 1057 = true :=
  row_decoded_column integerGrams directData pair2111 pair1057 1057 pair_query1057.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair1057 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2111 pair1057 49 53 18 22 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2111.permutations
    pair_query1057.permutations (row_hnum_of_cached_queries integerGrams directData pair2111 pair1057 2111 1057 200 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2111
    pair_query1057 holo_map200 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 18 22 53 19 2 12 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3301 ordered_query1527 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0343 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 22 18 53 219 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3305 ordered_query1259 mixed_map219 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 18 22 49 219 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3569 ordered_query1523 mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    22 18 49 19 2 16 3 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3573 ordered_query1255 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0451 (by decide +kernel) )) scalar063_05)

theorem coefficient_2111_1379 :
    rowColumnCheck integerGrams directData pair2111 1379 = true :=
  row_decoded_column integerGrams directData pair2111 pair1379 1379 pair_query1379.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair1379 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2111 pair1379 49 53 25 29 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2111.permutations
    pair_query1379.permutations (row_hnum_of_cached_queries integerGrams directData pair2111 pair1379 2111 1379 200 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2111
    pair_query1379 holo_map200 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 25 29 53 51 2 12 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3308 ordered_query1996 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0343 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 29 25 53 251 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3312 ordered_query1728 mixed_map251 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 25 29 49 251 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3576 ordered_query1992 mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    29 25 49 51 2 16 3 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3580 ordered_query1724 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0451 (by decide +kernel) )) scalar063_05)

theorem coefficient_2111_1652 :
    rowColumnCheck integerGrams directData pair2111 1652 = true :=
  row_decoded_column integerGrams directData pair2111 pair1652 1652 pair_query1652.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair1652 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2111 pair1652 49 53 32 36 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2111.permutations
    pair_query1652.permutations (row_hnum_of_cached_queries integerGrams directData pair2111 pair1652 2111 1652 200 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2111
    pair_query1652 holo_map200 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 32 36 53 49 2 12 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3315 ordered_query2465 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0343 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 36 32 53 249 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3319 ordered_query2197 mixed_map249 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 32 36 49 249 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3583 ordered_query2461 mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    36 32 49 49 2 16 3 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3587 ordered_query2193 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0451 (by decide +kernel) )) scalar063_05)

theorem coefficient_2111_1876 :
    rowColumnCheck integerGrams directData pair2111 1876 = true :=
  row_decoded_column integerGrams directData pair2111 pair1876 1876 pair_query1876.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair1876 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2111 pair1876 49 53 39 43 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2111.permutations
    pair_query1876.permutations (row_hnum_of_cached_queries integerGrams directData pair2111 pair1876 2111 1876 200 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2111
    pair_query1876 holo_map200 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 43 53 16 1 22 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3322 ordered_query2934 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0916 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 43 39 53 216 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3326 ordered_query2666 mixed_map216
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 39 43 49 216 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3590 ordered_query2930 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 53 43 39 49 16 1 26 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3594 ordered_query2662
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1072 (by decide +kernel) )) scalar063_00)

theorem coefficient_2111_2111 :
    rowColumnCheck integerGrams directData pair2111 2111 = true :=
  row_decoded_column integerGrams directData pair2111 pair2111 2111 pair_query2111.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair2111 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2111
    pair2111 49 53 49 53 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2111.permutations pair_query2111.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2111 pair2111 2111 2111 200 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2111 pair_query2111 holo_map200
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 53 53 0 0 49 53 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3332 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3336 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 53
    49 53 200 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3336 ordered_query3336 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 49 53 49 200 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3600
    ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 53 49 49 0 0 53 49 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3604 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3600 (by decide +kernel) )) scalar063_06)

theorem coefficient_2111_2246 :
    rowColumnCheck integerGrams directData pair2111 2246 = true :=
  row_decoded_column integerGrams directData pair2111 pair2246 2246 pair_query2246.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2111 pair2246 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2111 pair2246 49 53 59 63 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2111.permutations
    pair_query2246.permutations (row_hnum_of_cached_queries integerGrams directData pair2111 pair2246 2111 2246 200 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2111
    pair_query2246 holo_map200 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 63 53 1 1 22 36 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3342 ordered_query4274 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0916 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 63 59 53 201 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3346 ordered_query4006 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 59 63 49 201 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3610 ordered_query4270 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    63 59 49 1 1 26 32 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3614 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1072 (by decide +kernel) )) scalar063_00)

theorem coefficient_2112_0018 :
    rowColumnCheck integerGrams directData pair2112 18 = true :=
  row_decoded_column integerGrams directData pair2112 pair0018 18 pair_query0018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0018 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2112 pair0018 49 54 0 18 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2112.permutations
    pair_query0018.permutations (row_hnum_of_cached_queries integerGrams directData pair2112 pair0018 2112 18 138 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2112
    pair_query0018 holo_map138 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 0 18 54 153 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3283 ordered_query1260 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    18 0 54 19 2 12 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3301 ordered_query0054 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0336 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 0 18 49 19 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3618 ordered_query1255 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 18 0 49 153 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3636 ordered_query0049 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) )) scalar063_04)

theorem coefficient_2112_0085 :
    rowColumnCheck integerGrams directData pair2112 85 = true :=
  row_decoded_column integerGrams directData pair2112 pair0085 85 pair_query0085.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0085 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2112 pair0085 49 54 1 19 0 0 0 0 0 pair_query2112.permutations pair_query0085.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2112 pair0085 2112 85 138 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0085 holo_map138 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    1 19 54 145 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3284 ordered_query1327 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 19 1 54 27 3 9 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3302 ordered_query0121 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 1 19 49 27 3 11 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3619 ordered_query1322 mixed_map027 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 19 1 49 145 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3637 ordered_query0116 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_2112_0147 :
    rowColumnCheck integerGrams directData pair2112 147 = true :=
  row_decoded_column integerGrams directData pair2112 pair0147 147 pair_query0147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0147 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2112 pair0147 49 54 2 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2112.permutations
    pair_query0147.permutations (row_hnum_of_cached_queries integerGrams directData pair2112 pair0147 2112 147 138 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2112
    pair_query0147 holo_map138 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 2 16 54 17 1 12 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3285 ordered_query1126 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0487 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 16 2 54 155 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3299 ordered_query0188 mixed_map155 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 2 16 49 155 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3620 ordered_query1121 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    16 2 49 17 1 17 2 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3634 ordered_query0183 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0682 (by decide +kernel) )) scalar063_03)

theorem coefficient_2112_0212 :
    rowColumnCheck integerGrams directData pair2112 212 = true :=
  row_decoded_column integerGrams directData pair2112 pair0212 212 pair_query0212.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0212 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2112 pair0212 49 54 3 17 0 0 0 0 0 pair_query2112.permutations pair_query0212.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2112 pair0212 2112 212 138 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2112 pair_query0212 holo_map138 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    3 17 54 25 2 18 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3286 ordered_query1193 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 17 3 54 147 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3300 ordered_query0255 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 3 17 49 147 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3621 ordered_query1188 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 17 3 49 25 2 14 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3635 ordered_query0250 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_2112_0401 :
    rowColumnCheck integerGrams directData pair2112 401 = true :=
  row_decoded_column integerGrams directData pair2112 pair0401 401 pair_query0401.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0401 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2112 pair0401 49 54 6 20 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2112.permutations
    pair_query0401.permutations (row_hnum_of_cached_queries integerGrams directData pair2112 pair0401 2112 401 138 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2112
    pair_query0401 holo_map138 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 6 20 54 21 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3289 ordered_query1394 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    20 6 54 159 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3303 ordered_query0456 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 6 20 49 159 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3624
    ordered_query1389 mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 20 6 49 21 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3638 ordered_query0451 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2112_0636 :
    rowColumnCheck integerGrams directData pair2112 636 = true :=
  row_decoded_column integerGrams directData pair2112 pair0636 636 pair_query0636.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0636 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2112 pair0636 49 54 10 21 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2112.permutations
    pair_query0636.permutations (row_hnum_of_cached_queries integerGrams directData pair2112 pair0636 2112 636 138 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2112
    pair_query0636 holo_map138 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 21 54 85 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3293 ordered_query1461 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    21 10 54 223 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3304 ordered_query0724 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 10 21 49 223 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3628
    ordered_query1456 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 21 10 49 85 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3639 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2112_0855 :
    rowColumnCheck integerGrams directData pair2112 855 = true :=
  row_decoded_column integerGrams directData pair2112 pair0855 855 pair_query0855.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair0855 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2112 pair0855 49 54 14 22 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2112.permutations
    pair_query0855.permutations (row_hnum_of_cached_queries integerGrams directData pair2112 pair0855 2112 855 138 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2112
    pair_query0855 holo_map138 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 14 22 54 81 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3297 ordered_query1528 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    22 14 54 219 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3305 ordered_query0992 mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 14 22 49 219 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3632
    ordered_query1523 mixed_map219 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 22 14 49 81 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3640 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2112_1297 :
    rowColumnCheck integerGrams directData pair2112 1297 = true :=
  row_decoded_column integerGrams directData pair2112 pair1297 1297 pair_query1297.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1297 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2112 pair1297 49 54 23 32 0 0 0 0 0 pair_query2112.permutations pair_query1297.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2112 pair1297 2112 1297 138 2 6 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1297 holo_map138 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    23 32 54 187 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3306 ordered_query2198 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 32 23 54 49 2 12 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3315 ordered_query1595 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0344 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 23 32 49 49 2 19 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3641 ordered_query2193
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0535 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 32 23 49 187 3 12 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3650 ordered_query1590 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2112_1341 :
    rowColumnCheck integerGrams directData pair2112 1341 = true :=
  row_decoded_column integerGrams directData pair2112 pair1341 1341 pair_query1341.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1341 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2112
    pair1341 49 54 24 33 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2112.permutations pair_query1341.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2112 pair1341 2112 1341 138 2 6 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1341 holo_map138
    holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 24 33 54 179 3 9 6 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3307 ordered_query2265 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 33 24 54 57 3 9 5 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3316 ordered_query1662 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 24 33 49 57 3 13 4 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3642
    ordered_query2260 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 33 24 49 179 3 12 4
    18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3651 ordered_query1657 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2112_1380 :
    rowColumnCheck integerGrams directData pair2112 1380 = true :=
  row_decoded_column integerGrams directData pair2112 pair1380 1380 pair_query1380.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1380 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2112 pair1380 49 54 25 30 0 0 0 0 0 pair_query2112.permutations pair_query1380.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2112 pair1380 2112 1380 138 2 6 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query2112 pair_query1380 holo_map138 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    25 30 54 51 2 12 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3308 ordered_query2064 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 30 25 54 185 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3313 ordered_query1729 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 25 30 49 185 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3643 ordered_query2059
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 30 25 49 51 2 18 3 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3648 ordered_query1724 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )) scalar065_10)

theorem coefficient_2112_1422 :
    rowColumnCheck integerGrams directData pair2112 1422 = true :=
  row_decoded_column integerGrams directData pair2112 pair1422 1422 pair_query1422.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1422 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2112 pair1422 49 54 26 31 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2112.permutations
    pair_query1422.permutations (row_hnum_of_cached_queries integerGrams directData pair2112 pair1422 2112 1422 138 2 6 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2112
    pair_query1422 holo_map138 holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 26 31 54 59 3 9 6 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3309 ordered_query2131 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    31 26 54 177 3 9 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3314 ordered_query1796 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0167 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 26 31 49 177 3 13 4 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3644 ordered_query2126 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0238 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 31 26 49 59 3 12 4 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3649 ordered_query1791 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) )) scalar063_02)

theorem coefficient_2112_1877 :
    rowColumnCheck integerGrams directData pair2112 1877 = true :=
  row_decoded_column integerGrams directData pair2112 pair1877 1877 pair_query1877.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair1877 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2112 pair1877 49 54 39 44 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2112.permutations
    pair_query1877.permutations (row_hnum_of_cached_queries integerGrams directData pair2112 pair1877 2112 1877 138 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2112
    pair_query1877 holo_map138 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 44 54 16 1 22 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3322 ordered_query3002 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0917 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 44 39 54 154 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3327 ordered_query2667
    First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 39 44 49 154 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3657 ordered_query2997 First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 44 39 49 16 1 27 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3662 ordered_query2662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1112 (by decide +kernel) )) scalar063_00)

theorem coefficient_2112_2112 :
    rowColumnCheck integerGrams directData pair2112 2112 = true :=
  row_decoded_column integerGrams directData pair2112 pair2112 2112 pair_query2112.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair2112 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2112
    pair2112 49 54 49 54 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2112.permutations pair_query2112.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2112 pair2112 2112 2112 138 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2112 pair_query2112 holo_map138
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 54 54 0 0 49 54 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3332 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3337 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 54
    49 54 138 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3337 ordered_query3337 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 49 54 49 138 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3667
    ordered_query3667 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 49 49 0 0 54 49 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3672 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3667 (by decide +kernel) )) scalar063_06)

theorem coefficient_2112_2247 :
    rowColumnCheck integerGrams directData pair2112 2247 = true :=
  row_decoded_column integerGrams directData pair2112 pair2247 2247 pair_query2247.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2112 pair2247 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2112 pair2247 49 54 59 64 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2112.permutations
    pair_query2247.permutations (row_hnum_of_cached_queries integerGrams directData pair2112 pair2247 2112 2247 138 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2112
    pair_query2247 holo_map138 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 64 54 1 1 22 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3342 ordered_query4342 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0917 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 64 59 54 139 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3347 ordered_query4007 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 59 64 49 139 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3677 ordered_query4337 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    64 59 49 1 1 27 32 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3682 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1112 (by decide +kernel) )) scalar063_00)

theorem coefficient_2113_0025 :
    rowColumnCheck integerGrams directData pair2113 25 = true :=
  row_decoded_column integerGrams directData pair2113 pair0025 25 pair_query0025.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0025 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2113 pair0025 49 55 0 25 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2113.permutations
    pair_query0025.permutations (row_hnum_of_cached_queries integerGrams directData pair2113 pair0025 2113 25 170 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2113
    pair_query0025 holo_map170 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 0 25 55 153 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3283 ordered_query1730 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    25 0 55 51 2 12 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3308 ordered_query0055 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0336 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 0 25 49 51 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3685 ordered_query1724 First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 25 0 49 153 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3710 ordered_query0049 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) )) scalar063_04)

theorem coefficient_2113_0092 :
    rowColumnCheck integerGrams directData pair2113 92 = true :=
  row_decoded_column integerGrams directData pair2113 pair0092 92 pair_query0092.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0092 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2113 pair0092 49 55 1 26 0 0 0 0 0 pair_query2113.permutations pair_query0092.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2113 pair0092 2113 92 170 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0092 holo_map170 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    1 26 55 145 2 18 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3284 ordered_query1797 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 26 1 55 59 3 9 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3309 ordered_query0122 mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 1 26 49 59 3 11 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3686 ordered_query1791 mixed_map059 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 26 1 49 145 2 15 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3711 ordered_query0116 mixed_map145
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

theorem coefficient_2113_0154 :
    rowColumnCheck integerGrams directData pair2113 154 = true :=
  row_decoded_column integerGrams directData pair2113 pair0154 154 pair_query0154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0154 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2113 pair0154 49 55 2 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2113.permutations
    pair_query0154.permutations (row_hnum_of_cached_queries integerGrams directData pair2113 pair0154 2113 154 170 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2113
    pair_query0154 holo_map170 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 2 23 55 17 1 12 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3285 ordered_query1596 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0488 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 23 2 55 187 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3306 ordered_query0189 mixed_map187 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 2 23 49 187 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3687 ordered_query1590 mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    23 2 49 17 1 18 2 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3708 ordered_query0183 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0722 (by decide +kernel) )) scalar063_03)

theorem coefficient_2113_0219 :
    rowColumnCheck integerGrams directData pair2113 219 = true :=
  row_decoded_column integerGrams directData pair2113 pair0219 219 pair_query0219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0219 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2113 pair0219 49 55 3 24 0 0 0 0 0 pair_query2113.permutations pair_query0219.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2113 pair0219 2113 219 170 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0219 holo_map170 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    3 24 55 25 2 18 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3286 ordered_query1663 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0510 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 24 3 55 179 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3307 ordered_query0256 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 3 24 49 179 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3688 ordered_query1657 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 24 3 49 25 2 15 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3709 ordered_query0250 mixed_map025
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0429 (by decide +kernel) )) scalar065_10)

theorem coefficient_2113_0408 :
    rowColumnCheck integerGrams directData pair2113 408 = true :=
  row_decoded_column integerGrams directData pair2113 pair0408 408 pair_query0408.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0408 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2113 pair0408 49 55 6 27 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2113.permutations
    pair_query0408.permutations (row_hnum_of_cached_queries integerGrams directData pair2113 pair0408 2113 408 170 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2113
    pair_query0408 holo_map170 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 6 27 55 21 2 12 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3289 ordered_query1864 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0342 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    27 6 55 191 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3310 ordered_query0457 mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 6 27 49 191 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3691
    ordered_query1858 mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 27 6 49 21 2 15 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3712 ordered_query0451 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0423
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2113_0643 :
    rowColumnCheck integerGrams directData pair2113 643 = true :=
  row_decoded_column integerGrams directData pair2113 pair0643 643 pair_query0643.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0643 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2113 pair0643 49 55 10 28 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2113.permutations
    pair_query0643.permutations (row_hnum_of_cached_queries integerGrams directData pair2113 pair0643 2113 643 170 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2113
    pair_query0643 holo_map170 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 28 55 85 2 12 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3293 ordered_query1931 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0342 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    28 10 55 255 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3311 ordered_query0725 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 10 28 49 255 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3695
    ordered_query1925 mixed_map255 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 28 10 49 85 2 15 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3713 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0423
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2113_0862 :
    rowColumnCheck integerGrams directData pair2113 862 = true :=
  row_decoded_column integerGrams directData pair2113 pair0862 862 pair_query0862.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0862 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2113 pair0862 49 55 14 29 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2113.permutations
    pair_query0862.permutations (row_hnum_of_cached_queries integerGrams directData pair2113 pair0862 2113 862 170 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2113
    pair_query0862 holo_map170 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 14 29 55 81 2 12 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3297 ordered_query1998 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0342 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    29 14 55 251 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3312 ordered_query0993 mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 14 29 49 251 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3699
    ordered_query1992 mixed_map251 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 29 14 49 81 2 15 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3714 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0423
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2113_0968 :
    rowColumnCheck integerGrams directData pair2113 968 = true :=
  row_decoded_column integerGrams directData pair2113 pair0968 968 pair_query0968.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair0968 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2113 pair0968 49 55 16 32 0 0 0 0 0 pair_query2113.permutations pair_query0968.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2113 pair0968 2113 968 170 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2113 pair_query0968 holo_map170 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    49 16 32 55 155 3 8 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3299 ordered_query2199 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 32 16 55 49 2 12 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3315 ordered_query1127 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 16 32 49 49 2 18 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3701 ordered_query2193
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 32 16 49 155 3 12 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3717 ordered_query1121 mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_2113_1019 :
    rowColumnCheck integerGrams directData pair2113 1019 = true :=
  row_decoded_column integerGrams directData pair2113 pair1019 1019 pair_query1019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair1019 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2113 pair1019 49 55 17 33 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query2113.permutations
    pair_query1019.permutations (row_hnum_of_cached_queries integerGrams directData pair2113 pair1019 2113 1019 170 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query2113
    pair_query1019 holo_map170 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 17 33 55 147 3 9 6 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3300 ordered_query2266 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    33 17 55 57 3 9 6 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3316 ordered_query1194 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 17 33 49 57 3 12 4 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3702 ordered_query2260 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 55 33 17 49 147 3 12 4 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3718 ordered_query1188 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) )) scalar063_02)

theorem coefficient_2113_1065 :
    rowColumnCheck integerGrams directData pair2113 1065 = true :=
  row_decoded_column integerGrams directData pair2113 pair1065 1065 pair_query1065.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair1065 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2113 pair1065 49 55 18 30 0 0 0 0 0 pair_query2113.permutations pair_query1065.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2113 pair1065 2113 1065 170 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2113 pair_query1065 holo_map170 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    49 18 30 55 19 2 12 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3301 ordered_query2065 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0345 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 30 18 55 185 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3313 ordered_query1261 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 18 30 49 185 3 12 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3703 ordered_query2059
    First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 30 18 49 19 2 18 3 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3715 ordered_query1255 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0507 (by decide +kernel) )) scalar065_10)

theorem coefficient_2113_1114 :
    rowColumnCheck integerGrams directData pair2113 1114 = true :=
  row_decoded_column integerGrams directData pair2113 pair1114 1114 pair_query1114.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair1114 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2113
    pair1114 49 55 19 31 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query2113.permutations pair_query1114.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2113 pair1114 2113 1114 170 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query2113 pair_query1114 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 19 31 55 27 3 9 6 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query3302 ordered_query2132 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 31 19 55 177 3 9 6 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3314 ordered_query1328 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 19 31 49 177 3 12 4 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3704
    ordered_query2126 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 31 19 49 27 3 12 4 18
    1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3716 ordered_query1322 mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0220
    (by decide +kernel) )) scalar063_01)

theorem coefficient_2113_1878 :
    rowColumnCheck integerGrams directData pair2113 1878 = true :=
  row_decoded_column integerGrams directData pair2113 pair1878 1878 pair_query1878.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair1878 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2113 pair1878 49 55 39 45 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2113.permutations
    pair_query1878.permutations (row_hnum_of_cached_queries integerGrams directData pair2113 pair1878 2113 1878 170 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2113
    pair_query1878 holo_map170 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 45 55 16 1 22 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3322 ordered_query3070 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0918 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 45 39 55 186 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3328 ordered_query2668
    First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 39 45 49 186 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3724 ordered_query3064 First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 45 39 49 16 1 28 32 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3730 ordered_query2662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1152 (by decide +kernel) )) scalar063_00)

theorem coefficient_2113_2113 :
    rowColumnCheck integerGrams directData pair2113 2113 = true :=
  row_decoded_column integerGrams directData pair2113 pair2113 2113 pair_query2113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair2113 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2113
    pair2113 49 55 49 55 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query2113.permutations pair_query2113.permutations
    (row_hnum_of_cached_queries integerGrams directData pair2113 pair2113 2113 2113 170 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query2113 pair_query2113 holo_map170
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 55 55 0 0 49 55 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query3332 ordered_query3740 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3338 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 55
    49 55 170 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3338 ordered_query3338 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 49 55 49 170 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3734
    ordered_query3734 mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 55 49 49 0 0 55 49 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3740 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3734 (by decide +kernel) )) scalar063_06)

theorem coefficient_2113_2248 :
    rowColumnCheck integerGrams directData pair2113 2248 = true :=
  row_decoded_column integerGrams directData pair2113 pair2248 2248 pair_query2248.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2113 pair2248 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair2113 pair2248 49 55 59 65 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query2113.permutations
    pair_query2248.permutations (row_hnum_of_cached_queries integerGrams directData pair2113 pair2248 2113 2248 170 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query2113
    pair_query2248 holo_map170 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 65 55 1 1 22 38 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query3342 ordered_query4410 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0918 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 65 59 55 171 3 14 16 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3348 ordered_query4008 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 59 65 49 171 3 15 17 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3744 ordered_query4404 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55
    65 59 49 1 1 28 32 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3750 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1152 (by decide +kernel) )) scalar063_00)

theorem coefficient_2114_0032 :
    rowColumnCheck integerGrams directData pair2114 32 = true :=
  row_decoded_column integerGrams directData pair2114 pair0032 32 pair_query0032.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0032 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2114 pair0032 49 56 0 32 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query2114.permutations
    pair_query0032.permutations (row_hnum_of_cached_queries integerGrams directData pair2114 pair0032 2114 32 168 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query2114
    pair_query0032 holo_map168 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 0 32 56 153 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3283 ordered_query2200 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    32 0 56 49 2 12 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3315 ordered_query0056 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0336 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 0 32 49 49 2 17 3 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3752 ordered_query2193 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0479 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 56 32 0 49 153 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3784 ordered_query0049 mixed_map153 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_2114_0099 :
    rowColumnCheck integerGrams directData pair2114 99 = true :=
  row_decoded_column integerGrams directData pair2114 pair0099 99 pair_query0099.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0099 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2114 pair0099 49 56 1 33 0 0 0 0 0 pair_query2114.permutations pair_query0099.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2114 pair0099 2114 99 168 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2114 pair_query0099 holo_map168 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    1 33 56 145 2 18 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3284 ordered_query2267 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 33 1 56 57 3 9 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3316 ordered_query0123 First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 1 33 49 57 3 11 4 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3753 ordered_query2260
    First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 33 1 49 145 2 16 9 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3785 ordered_query0116 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_2114_0161 :
    rowColumnCheck integerGrams directData pair2114 161 = true :=
  row_decoded_column integerGrams directData pair2114 pair0161 161 pair_query0161.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0161 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2114 pair0161 49 56 2 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query2114.permutations
    pair_query0161.permutations (row_hnum_of_cached_queries integerGrams directData pair2114 pair0161 2114 161 168 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query2114
    pair_query0161 holo_map168 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 2 30 56 17 1 12 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query3285 ordered_query2066 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0489 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 30 2 56 185 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3313 ordered_query0190 First066Data.first066_mixed_map185
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 2 30 49 185 3 11 1 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3754 ordered_query2059 First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 56 30 2 49 17 1 19 2 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3782 ordered_query0183 First066Data.first066_mixed_map017
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0762 (by decide +kernel) )) scalar063_03)

theorem coefficient_2114_0226 :
    rowColumnCheck integerGrams directData pair2114 226 = true :=
  row_decoded_column integerGrams directData pair2114 pair0226 226 pair_query0226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0226 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair2114 pair0226 49 56 3 31 0 0 0 0 0 pair_query2114.permutations pair_query0226.permutations (row_hnum_of_cached_queries integerGrams directData
    pair2114 pair0226 2114 226 168 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query2114 pair_query0226 holo_map168 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    3 31 56 25 2 18 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3286 ordered_query2133 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 49 31 3 56 177 3 9 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3314 ordered_query0257 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 3 31 49 177 3 11 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3755 ordered_query2126
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0202 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 31 3 49 25 2 16 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3783 ordered_query0250 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )) scalar065_10)

theorem coefficient_2114_0415 :
    rowColumnCheck integerGrams directData pair2114 415 = true :=
  row_decoded_column integerGrams directData pair2114 pair0415 415 pair_query0415.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0415 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2114 pair0415 49 56 6 34 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2114.permutations
    pair_query0415.permutations (row_hnum_of_cached_queries integerGrams directData pair2114 pair0415 2114 415 168 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2114
    pair_query0415 holo_map168 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 6 34 56 21 2 12 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3289 ordered_query2334 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0343 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    34 6 56 189 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3317 ordered_query0458 mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 6 34 49 189 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3758
    ordered_query2327 mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 34 6 49 21 2 16 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3786 ordered_query0451 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0451
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2114_0650 :
    rowColumnCheck integerGrams directData pair2114 650 = true :=
  row_decoded_column integerGrams directData pair2114 pair0650 650 pair_query0650.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0650 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2114 pair0650 49 56 10 35 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2114.permutations
    pair_query0650.permutations (row_hnum_of_cached_queries integerGrams directData pair2114 pair0650 2114 650 168 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2114
    pair_query0650 holo_map168 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 35 56 85 2 12 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3293 ordered_query2401 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0343 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    35 10 56 253 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3318 ordered_query0726 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 10 35 49 253 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3762
    ordered_query2394 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 35 10 49 85 2 16 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3787 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0451
    (by decide +kernel) )) scalar063_05)

theorem coefficient_2114_0869 :
    rowColumnCheck integerGrams directData pair2114 869 = true :=
  row_decoded_column integerGrams directData pair2114 pair0869 869 pair_query0869.decode (row_coefficient_of_phase_gram_values integerGrams directData pair2114 pair0869 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair2114 pair0869 49 56 14 36 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query2114.permutations
    pair_query0869.permutations (row_hnum_of_cached_queries integerGrams directData pair2114 pair0869 2114 869 168 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query2114
    pair_query0869 holo_map168 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 14 36 56 81 2 12 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query3297 ordered_query2468 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0343 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    36 14 56 249 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3319 ordered_query0994 mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 14 36 49 249 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3766
    ordered_query2461 mixed_map249 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 56 36 14 49 81 2 16 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3788 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0451
    (by decide +kernel) )) scalar063_05)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
