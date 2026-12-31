/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First035/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First035/ColumnBatches/Batch002.coefficient_1761_0711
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.CachedPart00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.CachedPart03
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

theorem coefficient_1761_0711 :
    rowColumnCheck integerGrams directData pair1761 711 = true :=
  row_decoded_column integerGrams directData pair1761 pair0711 711 pair_query0711.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair0711 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1761 pair0711 35 46 11 40 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1761.permutations
    pair_query0711.permutations (row_hnum_of_cached_queries integerGrams directData pair1761 pair0711 1761 711 69 2 7 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1761
    pair_query0711 holo_map069 holo_dim2 holo_nums2 entry_holo2_0102 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 11 40 46 160 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2356 ordered_query2726 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 40 11 46 229 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2385 ordered_query0783 mixed_map229 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 11 40 35 229 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query3093 ordered_query2715 mixed_map229 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    40 11 35 160 2 14 3 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3122 ordered_query0772 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0395 (by decide +kernel) )) scalar063_05)

theorem coefficient_1761_0767 :
    rowColumnCheck integerGrams directData pair1761 767 = true :=
  row_decoded_column integerGrams directData pair1761 pair0767 767 pair_query0767.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair0767 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1761 pair0767 35 46 12 41 0 0 0 0 0 pair_query1761.permutations pair_query0767.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1761 pair0767 1761 767 69 2 7 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1761 pair_query0767 holo_map069 holo_dim2 holo_nums2 entry_holo2_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    12 41 46 36 2 18 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2357 ordered_query2793 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 41 12 46 97 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2386 ordered_query0850 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 12 41 35 97 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3094 ordered_query2782
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 41 12 35 36 2 14 9 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3123 ordered_query0839 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_1761_1220 :
    rowColumnCheck integerGrams directData pair1761 1220 = true :=
  row_decoded_column integerGrams directData pair1761 pair1220 1220 pair_query1220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair1220 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1761 pair1220 35 46 21 44 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1761.permutations
    pair_query1220.permutations (row_hnum_of_cached_queries integerGrams directData pair1761 pair1220 1761 1220 69 2 7 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1761
    pair_query1220 holo_map069 holo_dim2 holo_nums2 entry_holo2_0103 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 44 46 34 1 35 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2366 ordered_query2994 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1427 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 44 21 46 103 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2389 ordered_query1453 mixed_map103
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 21 44 35 103 3 13 12 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3103 ordered_query2983 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 44 21 35 34 1 37 25 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3126 ordered_query1442
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1505 (by decide +kernel) )) scalar063_00)

theorem coefficient_1761_1515 :
    rowColumnCheck integerGrams directData pair1761 1515 = true :=
  row_decoded_column integerGrams directData pair1761 pair1515 1515 pair_query1515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair1515 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1761 pair1515 35 46 28 45 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1761.permutations
    pair_query1515.permutations (row_hnum_of_cached_queries integerGrams directData pair1761 pair1515 1761 1515 69 2 7 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1761
    pair_query1515 holo_map069 holo_dim2 holo_nums2 entry_holo2_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 28 45 46 2 1 35 27 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query2373 ordered_query3061 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1427 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 45 28 46 71 3 6 5 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2390 ordered_query1922 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 28 45 35 71 3 13 12 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3110 ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    45 28 35 2 1 37 25 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3127 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1505 (by decide +kernel) )) scalar063_00)

theorem coefficient_1761_1761 :
    rowColumnCheck integerGrams directData pair1761 1761 = true :=
  row_decoded_column integerGrams directData pair1761 pair1761 1761 pair_query1761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair1761 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1761
    pair1761 35 46 35 46 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1761.permutations pair_query1761.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1761 pair1761 1761 1761 69 2 7 7 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1761 pair_query1761 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 46 46 0 0 35 46 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 46
    35 46 69 2 7 7 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2391 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0203 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 35 46 35 69 2 16 16 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3117
    ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0464 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 35 35 0 0 46 35 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3128 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3117 (by decide +kernel) )) scalar063_06)

theorem coefficient_1761_2083 :
    rowColumnCheck integerGrams directData pair1761 2083 = true :=
  row_decoded_column integerGrams directData pair1761 pair2083 2083 pair_query2083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair2083 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1761 pair2083 35 46 47 62 0 0 0 0 0 pair_query1761.permutations pair_query2083.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1761 pair2083 1761 2083 69 2 7 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1761 pair_query2083 holo_map069 holo_dim2 holo_nums2 entry_holo2_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    47 62 46 117 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2392 ordered_query4200 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 35 62 47 46 48 2 6 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2407 ordered_query3195 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 47 62 35 48 2 25 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3129 ordered_query4189
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 62 47 35 117 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3144 ordered_query3184 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_1761_2154 :
    rowColumnCheck integerGrams directData pair1761 2154 = true :=
  row_decoded_column integerGrams directData pair1761 pair2154 2154 pair_query2154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair2154 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1761
    pair2154 35 46 51 63 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1761.permutations pair_query2154.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1761 pair2154 1761 2154 69 2 7 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1761 pair_query2154 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 51 63 46 113 3 3 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2396 ordered_query4267 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 63
    51 46 52 3 3 14 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2408 ordered_query3463 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 51 63 35 52 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920
    IntegerQuarticData.mixed3 ordered_query3133 ordered_query4256 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 63 51 35 113 3 15 10 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3145 ordered_query3452 First066Data.first066_mixed_map113
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) )) scalar063_01)

theorem coefficient_1761_2163 :
    rowColumnCheck integerGrams directData pair1761 2163 = true :=
  row_decoded_column integerGrams directData pair1761 pair2163 2163 pair_query2163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair2163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1761 pair2163 35 46 52 57 0 0 0 0 0 pair_query1761.permutations pair_query2163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1761 pair2163 1761 2163 69 2 7 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1761 pair_query2163 holo_map069 holo_dim2 holo_nums2 entry_holo2_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    52 57 46 49 2 6 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2397 ordered_query3865 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 57 52 46 116 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2402 ordered_query3530 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 52 57 35 116 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3134 ordered_query3854
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 57 52 35 49 2 21 15 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3139 ordered_query3519 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )) scalar065_10)

theorem coefficient_1761_2181 :
    rowColumnCheck integerGrams directData pair1761 2181 = true :=
  row_decoded_column integerGrams directData pair1761 pair2181 2181 pair_query2181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1761 pair2181 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1761 pair2181 35 46 53 61 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1761.permutations
    pair_query2181.permutations (row_hnum_of_cached_queries integerGrams directData pair1761 pair2181 1761 2181 69 2 7 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1761
    pair_query2181 holo_map069 holo_dim2 holo_nums2 entry_holo2_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 53 61 46 53 3 3 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2398 ordered_query4133 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 61 53 46 112 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2406 ordered_query3597 First066Data.first066_mixed_map112
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 53 61 35 112 3 17 10 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3135 ordered_query4122 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 61 53 35 53 3 15 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3143 ordered_query3586
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_1762_0556 :
    rowColumnCheck integerGrams directData pair1762 556 = true :=
  row_decoded_column integerGrams directData pair1762 pair0556 556 pair_query0556.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1762 pair0556 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1762
    pair0556 35 47 8 56 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1762.permutations pair_query0556.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1762 pair0556 1762 556 117 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1762 pair_query0556 holo_map117
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 56 47 32 1 15 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query2353 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 56
    8 47 85 2 7 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2401 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0197
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 56 35 85 2 10 16 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3157 ordered_query3787 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0296 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 56 8 35 32 1 8 5 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3205 ordered_query0571 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0325 (by decide +kernel) ))
    scalar036_02)

theorem coefficient_1762_1231 :
    rowColumnCheck integerGrams directData pair1762 1231 = true :=
  row_decoded_column integerGrams directData pair1762 pair1231 1231 pair_query1231.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1762 pair1231 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1762 pair1231 35 47 21 55 0 0 0 0 0 pair_query1762.permutations pair_query1231.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1762 pair1231 1762 1231 117 3 2 6 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1762 pair_query1231 holo_map117 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    21 55 47 34 1 35 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2366 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1418 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 35 55 21 47 87 3 6 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2400 ordered_query1454 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 21 55 35 87 3 7 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3170 ordered_query3720 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 55 21 35 34 1 8 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3204 ordered_query1442
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_1762_1524 :
    rowColumnCheck integerGrams directData pair1762 1524 = true :=
  row_decoded_column integerGrams directData pair1762 pair1524 1524 pair_query1524.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1762 pair1524 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1762 pair1524 35 47 28 54 0 0 0 0 0 pair_query1762.permutations pair_query1524.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1762 pair1524 1762 1524 117 3 2 5 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1762 pair_query1524 holo_map117 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    28 54 47 2 1 35 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2373 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1418 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 54 28 47 119 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2399 ordered_query1923 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 28 54 35 119 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3177 ordered_query3653 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 54 28 35 2 1 8 25 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3203 ordered_query1911
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_1762_1597 :
    rowColumnCheck integerGrams directData pair1762 1597 = true :=
  row_decoded_column integerGrams directData pair1762 pair1597 1597 pair_query1597.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1762 pair1597 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1762
    pair1597 35 47 30 52 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1762.permutations pair_query1597.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1762 pair1597 1762 1597 117 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1762 pair_query1597 holo_map117
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 52 47 68 1 16 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query2375 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0658 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 52 30 47 49 2 6 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query2397 ordered_query2057 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 30 52 35 49 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3179
    ordered_query3519 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 30 35 68 1 8 6 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3201 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0326
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1762_1736 :
    rowColumnCheck integerGrams directData pair1762 1736 = true :=
  row_decoded_column integerGrams directData pair1762 pair1736 1736 pair_query1736.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1762 pair1736 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1762 pair1736 35 47 34 53 0 0 0 0 0 pair_query1762.permutations pair_query1736.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1762 pair1736 1762 1736 117 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1762 pair_query1736 holo_map117 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    34 53 47 64 1 26 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2379 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1058 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 53 34 47 53 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2398 ordered_query2325 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 34 53 35 53 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3183 ordered_query3586
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 34 35 64 1 8 36 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3202 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0356 (by decide +kernel) )) scalar065_10)

theorem coefficient_1762_1762 :
    rowColumnCheck integerGrams directData pair1762 1762 = true :=
  row_decoded_column integerGrams directData pair1762 pair1762 1762 pair_query1762.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1762 pair1762 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1762 pair1762 35 47 35 47 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1762.permutations
    pair_query1762.permutations (row_hnum_of_cached_queries integerGrams directData pair1762 pair1762 1762 1762 117 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1762
    pair_query1762 holo_map117 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 47 47 0 0 35 47 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query2380 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2392 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 47 35 47 117 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query2392 ordered_query2392 First066Data.first066_mixed_map117
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 35 47 35 117 3 7 7 18 1 1 64682748180780454786809397650
    64682748180780454786809397650 IntegerQuarticData.mixed3 ordered_query3184 ordered_query3184 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 47 47 35 35 0 0 47 35 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3196 ordered_query2380
    First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3184 (by decide +kernel) )) scalar036_03)

theorem coefficient_1762_1797 :
    rowColumnCheck integerGrams directData pair1762 1797 = true :=
  row_decoded_column integerGrams directData pair1762 pair1797 1797 pair_query1797.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1762 pair1797 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1762 pair1797 35 47 36 51 0 0 0 0 0 pair_query1762.permutations pair_query1797.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1762 pair1797 1762 1797 117 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1762 pair_query1797 holo_map117 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    36 51 47 4 1 26 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1058 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 51 36 47 113 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2396 ordered_query2459 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 36 51 35 113 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3185 ordered_query3452
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 36 35 4 1 8 36 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3200 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0356 (by decide +kernel) )) scalar065_10)

theorem coefficient_1762_1977 :
    rowColumnCheck integerGrams directData pair1762 1977 = true :=
  row_decoded_column integerGrams directData pair1762 pair1977 1977 pair_query1977.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1762 pair1977 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1762 pair1977 35 47 42 66 0 0 0 0 0 pair_query1762.permutations pair_query1977.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1762 pair1977 1762 1977 117 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1762 pair_query1977 holo_map117 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    42 66 47 33 2 6 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2387 ordered_query4469 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 66 42 47 84 2 7 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2411 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 66 35 84 2 20 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query4457
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 66 42 35 33 2 20 15 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3215 ordered_query2849 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )) scalar065_10)

theorem coefficient_1762_2063 :
    rowColumnCheck integerGrams directData pair1762 2063 = true :=
  row_decoded_column integerGrams directData pair1762 pair2063 2063 pair_query2063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1762 pair2063 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1762 pair2063 35 47 46 62 0 0 0 0 0 pair_query1762.permutations pair_query2063.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1762 pair2063 1762 2063 117 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1762 pair_query2063 holo_map117 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    46 62 47 69 2 7 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2391 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0221 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 62 46 47 48 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2407 ordered_query3129 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 46 62 35 48 2 20 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3195 ordered_query4189
    First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 62 46 35 69 2 20 16 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3211 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0576 (by decide +kernel) )) scalar065_10)

theorem coefficient_1763_0614 :
    rowColumnCheck integerGrams directData pair1763 614 = true :=
  row_decoded_column integerGrams directData pair1763 pair0614 614 pair_query0614.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1763 pair0614 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1763
    pair0614 35 48 9 56 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1763.permutations pair_query0614.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1763 pair0614 1763 614 125 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1763 pair_query0614 holo_map125
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 9 56 48 40 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2354 ordered_query3800 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 56
    9 48 85 2 7 2 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2401 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0198 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 9 56 35 85 2 11 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3225
    ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0324 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 56 9 35 40 2 6 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3272 ordered_query0638 First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0171 (by decide +kernel) )) scalar036_00)

theorem coefficient_1763_1633 :
    rowColumnCheck integerGrams directData pair1763 1633 = true :=
  row_decoded_column integerGrams directData pair1763 pair1633 1633 pair_query1633.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1763 pair1633 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1763
    pair1633 35 48 31 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1763.permutations pair_query1633.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1763 pair1633 1763 1633 125 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1763 pair_query1633 holo_map125
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 52 48 76 2 13 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2376 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 52 31 48 49 2 6 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2397 ordered_query2125 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 31 52 35 49 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3247
    ordered_query3519 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 31 35 76 2 6 4 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3268 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0172
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1763_1763 :
    rowColumnCheck integerGrams directData pair1763 1763 = true :=
  row_decoded_column integerGrams directData pair1763 pair1763 1763 pair_query1763.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1763 pair1763 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1763
    pair1763 35 48 35 48 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1763.permutations pair_query1763.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1763 pair1763 1763 1763 125 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1763 pair_query1763 holo_map125
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 48 48 0 0 35 48 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2393 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 48
    35 48 125 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2393 ordered_query2393 mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 35 48 35 125 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3251
    ordered_query3251 mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 35 35 0 0 48 35 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3264 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3251 (by decide +kernel) )) scalar036_04)

theorem coefficient_1764_0671 :
    rowColumnCheck integerGrams directData pair1764 671 = true :=
  row_decoded_column integerGrams directData pair1764 pair0671 671 pair_query0671.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1764 pair0671 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1764
    pair0671 35 49 10 56 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1764.permutations pair_query0671.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1764 pair0671 1764 671 253 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1764 pair_query0671 holo_map253
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 10 56 49 168 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2355 ordered_query3801 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 56
    10 49 85 2 7 3 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2401 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 56 35 85 2 12 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3293
    ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0352 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 56 10 35 168 2 6 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3339 ordered_query0705 First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0171 (by decide +kernel) )) scalar036_00)

theorem coefficient_1764_1668 :
    rowColumnCheck integerGrams directData pair1764 1668 = true :=
  row_decoded_column integerGrams directData pair1764 pair1668 1668 pair_query1668.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1764 pair1668 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1764
    pair1668 35 49 32 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1764.permutations pair_query1668.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1764 pair1668 1764 1668 253 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1764 pair_query1668 holo_map253
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 52 49 204 2 13 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2377 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 52 32 49 49 2 6 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2397 ordered_query2193 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 32 52 35 49 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3315
    ordered_query3519 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 32 35 204 2 6 4 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3335 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0172
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1764_1764 :
    rowColumnCheck integerGrams directData pair1764 1764 = true :=
  row_decoded_column integerGrams directData pair1764 pair1764 1764 pair_query1764.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1764 pair1764 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1764
    pair1764 35 49 35 49 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1764.permutations pair_query1764.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1764 pair1764 1764 1764 253 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1764 pair_query1764 holo_map253
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 49 49 0 0 35 49 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2394 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 49
    35 49 253 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2394 ordered_query2394 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 35 49 35 253 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3318
    ordered_query3318 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 35 35 0 0 49 35 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3332 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3318 (by decide +kernel) )) scalar036_04)

theorem coefficient_1765_0727 :
    rowColumnCheck integerGrams directData pair1765 727 = true :=
  row_decoded_column integerGrams directData pair1765 pair0727 727 pair_query0727.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1765 pair0727 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1765
    pair0727 35 50 11 56 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1765.permutations pair_query0727.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1765 pair0727 1765 727 245 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1765 pair_query0727 holo_map245
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 11 56 50 160 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2356 ordered_query3802 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 56
    11 50 85 2 7 4 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2401 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0200 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 56 35 85 2 13 16 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3361
    ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0380 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 56 11 35 160 2 6 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3406 ordered_query0772 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0171 (by decide +kernel) )) scalar036_00)

theorem coefficient_1765_1702 :
    rowColumnCheck integerGrams directData pair1765 1702 = true :=
  row_decoded_column integerGrams directData pair1765 pair1702 1702 pair_query1702.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1765 pair1702 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1765
    pair1702 35 50 33 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1765.permutations pair_query1702.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1765 pair1702 1765 1702 245 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1765 pair_query1702 holo_map245
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 52 50 196 2 13 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query2378 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 52 33 50 49 2 6 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query2397 ordered_query2261 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 33 52 35 49 2 13 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3383
    ordered_query3519 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 33 35 196 2 6 4 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3402 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0172
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1765_1765 :
    rowColumnCheck integerGrams directData pair1765 1765 = true :=
  row_decoded_column integerGrams directData pair1765 pair1765 1765 pair_query1765.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1765 pair1765 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1765
    pair1765 35 50 35 50 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1765.permutations pair_query1765.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1765 pair1765 1765 1765 245 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1765 pair_query1765 holo_map245
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 50 50 0 0 35 50 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2395 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 50
    35 50 245 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query2395 ordered_query2395 mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 35 50 35 245 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3385
    ordered_query3385 mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 35 35 0 0 50 35 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3400 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3385 (by decide +kernel) )) scalar036_04)

theorem coefficient_1766_0782 :
    rowColumnCheck integerGrams directData pair1766 782 = true :=
  row_decoded_column integerGrams directData pair1766 pair0782 782 pair_query0782.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1766 pair0782 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1766 pair0782 35 51 12 56 0 0 0 0 0 pair_query1766.permutations pair_query0782.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1766 pair0782 1766 782 113 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1766 pair_query0782 holo_map113 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    12 56 51 36 2 18 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2357 ordered_query3803 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 56 12 51 85 2 7 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2401 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 56 35 85 2 18 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0520 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 56 12 35 36 2 6 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3473 ordered_query0839
    First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) )) scalar065_10)

theorem coefficient_1766_1276 :
    rowColumnCheck integerGrams directData pair1766 1276 = true :=
  row_decoded_column integerGrams directData pair1766 pair1276 1276 pair_query1276.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1766 pair1276 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1766 pair1276 35 51 22 55 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1766.permutations
    pair_query1276.permutations (row_hnum_of_cached_queries integerGrams directData pair1766 pair1276 1766 1276 113 3 3 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1766
    pair_query1276 holo_map113 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 22 55 51 38 2 26 15 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2367 ordered_query3736 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    55 22 51 87 3 6 4 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2400 ordered_query1525 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0112 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 22 55 35 87 3 9 12 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3439
    ordered_query3720 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 55 22 35 38 2 6 23 28 1 (-1)
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3472 ordered_query1509 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0191
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1766_1562 :
    rowColumnCheck integerGrams directData pair1766 1562 = true :=
  row_decoded_column integerGrams directData pair1766 pair1562 1562 pair_query1562.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1766 pair1562 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1766
    pair1562 35 51 29 54 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1766.permutations pair_query1562.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1766 pair1562 1766 1562 113 3 3 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1766 pair_query1562
    holo_map113 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 54 51 6 2 26 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2374 ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 54 29 51 119 3 6 4 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2399 ordered_query1994 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0112
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 29 54 35 119 3 9 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3446 ordered_query3653
    mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 54 29 35 6 2 6 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3471 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0191 (by decide +kernel) )) scalar056_06)

theorem coefficient_1766_1598 :
    rowColumnCheck integerGrams directData pair1766 1598 = true :=
  row_decoded_column integerGrams directData pair1766 pair1598 1598 pair_query1598.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1766 pair1598 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1766 pair1598 35 51 30 53 0 0 0 0 0 pair_query1766.permutations pair_query1598.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1766 pair1598 1766 1598 113 3 3 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1766 pair_query1598 holo_map113 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    30 53 51 68 1 16 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2375 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0678 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 53 30 51 53 3 3 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2398 ordered_query2061 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 30 53 35 53 3 8 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3447 ordered_query3586
    First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 30 35 68 1 28 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3470 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1126 (by decide +kernel) )) scalar065_10)

theorem coefficient_1766_1735 :
    rowColumnCheck integerGrams directData pair1766 1735 = true :=
  row_decoded_column integerGrams directData pair1766 pair1735 1735 pair_query1735.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1766 pair1735 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1766
    pair1735 35 51 34 52 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1766.permutations pair_query1735.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1766 pair1735 1766 1735 113 3 3 4 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1766 pair_query1735
    holo_map113 holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 52 51 64 1 26 28 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2379 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    52 34 51 49 2 6 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2397 ordered_query2329 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 34 52 35 49 2 14 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3451 ordered_query3519 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0407 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 52 34 35 64 1 38 36 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3469 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1556 (by decide +kernel) )) scalar036_01)

theorem coefficient_1766_1766 :
    rowColumnCheck integerGrams directData pair1766 1766 = true :=
  row_decoded_column integerGrams directData pair1766 pair1766 1766 pair_query1766.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1766 pair1766 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1766
    pair1766 35 51 35 51 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1766.permutations pair_query1766.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1766 pair1766 1766 1766 113 3 3 3 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1766 pair_query1766 holo_map113
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 51 51 0 0 35 51 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query3468 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2396 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 51
    35 51 113 3 3 3 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2396 ordered_query2396 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 35 51 35 113 3 10 10 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query3452 ordered_query3452 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 51 35 35 0 0 51 35 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3468 ordered_query2380 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3452 (by decide +kernel) )) scalar056_13)

theorem coefficient_1766_1793 :
    rowColumnCheck integerGrams directData pair1766 1793 = true :=
  row_decoded_column integerGrams directData pair1766 pair1793 1793 pair_query1793.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1766 pair1793 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1766 pair1793 35 51 36 47 0 0 0 0 0 pair_query1766.permutations pair_query1793.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1766 pair1793 1766 1793 113 3 3 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1766 pair_query1793 holo_map113 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    36 47 51 4 1 26 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2381 ordered_query3200 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 47 36 51 117 3 2 4 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2392 ordered_query2463 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 36 47 35 117 3 9 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3453 ordered_query3184
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 47 36 35 4 1 18 36 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3464 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0756 (by decide +kernel) )) scalar065_10)

theorem coefficient_1766_2001 :
    rowColumnCheck integerGrams directData pair1766 2001 = true :=
  row_decoded_column integerGrams directData pair1766 pair2001 2001 pair_query2001.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1766 pair2001 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1766 pair2001 35 51 43 66 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1766.permutations
    pair_query2001.permutations (row_hnum_of_cached_queries integerGrams directData pair1766 pair2001 1766 2001 113 3 3 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1766
    pair_query2001 holo_map113 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 43 66 51 37 3 3 17 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2388 ordered_query4473 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 66 43 51 84 2 7 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2411 ordered_query2932 First066Data.first066_mixed_map084
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 43 66 35 84 2 22 16 28 1 1 (-2556943669287072203584182165)
    (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3460 ordered_query4457 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 66 43 35 37 3 14 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3483 ordered_query2916
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_1766_2064 :
    rowColumnCheck integerGrams directData pair1766 2064 = true :=
  row_decoded_column integerGrams directData pair1766 pair2064 2064 pair_query2064.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1766 pair2064 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1766
    pair2064 35 51 46 63 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1766.permutations pair_query2064.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1766 pair2064 1766 2064 113 3 3 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1766 pair_query2064
    holo_map113 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 46 63 51 69 2 7 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2391 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    63 46 51 52 3 3 17 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2408 ordered_query3133 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 46 63 35 52 3 14 10 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3463 ordered_query4256 First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 51 63 46 35 69 2 22 16 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3480 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0632 (by decide +kernel) )) scalar056_06)

theorem coefficient_1767_0056 :
    rowColumnCheck integerGrams directData pair1767 56 = true :=
  row_decoded_column integerGrams directData pair1767 pair0056 56 pair_query0056.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair0056 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1767 pair0056 35 52 0 56 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1767.permutations
    pair_query0056.permutations (row_hnum_of_cached_queries integerGrams directData pair1767 pair0056 1767 56 49 2 6 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1767
    pair_query0056 holo_map049 holo_dim2 holo_nums2 entry_holo2_0084 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 0 56 52 100 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2345 ordered_query3804 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 56 0 52 85 2 7 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2401 ordered_query0052 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 0 56 35 85 2 17 16 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3484 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0492 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52
    56 0 35 100 2 6 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3540 ordered_query0035 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0168 (by decide +kernel) )) scalar063_04)

theorem coefficient_1767_0991 :
    rowColumnCheck integerGrams directData pair1767 991 = true :=
  row_decoded_column integerGrams directData pair1767 pair0991 991 pair_query0991.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair0991 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1767 pair0991 35 52 16 55 0 0 0 0 0 pair_query1767.permutations pair_query0991.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1767 pair0991 1767 991 49 2 6 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1767 pair_query0991 holo_map049 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    16 55 52 102 2 25 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2361 ordered_query3737 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 55 16 52 87 3 6 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2400 ordered_query1124 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 16 55 35 87 3 8 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3500 ordered_query3720 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 55 16 35 102 2 6 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3539 ordered_query1107
    mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) )) scalar065_10)

theorem coefficient_1767_1319 :
    rowColumnCheck integerGrams directData pair1767 1319 = true :=
  row_decoded_column integerGrams directData pair1767 pair1319 1319 pair_query1319.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair1319 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1767 pair1319 35 52 23 54 0 0 0 0 0 pair_query1767.permutations pair_query1319.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1767 pair1319 1767 1319 49 2 6 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1767 pair_query1319 holo_map049 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    23 54 52 70 2 25 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2368 ordered_query3670 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 54 23 52 119 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2399 ordered_query1593 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 23 54 35 119 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3507 ordered_query3653 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 54 23 35 70 2 6 20 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3538 ordered_query1576 mixed_map070
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) )) scalar065_10)

theorem coefficient_1767_1592 :
    rowColumnCheck integerGrams directData pair1767 1592 = true :=
  row_decoded_column integerGrams directData pair1767 pair1592 1592 pair_query1592.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair1592 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1767 pair1592 35 52 30 47 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1767.permutations
    pair_query1592.permutations (row_hnum_of_cached_queries integerGrams directData pair1767 pair1592 1767 1592 49 2 6 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1767
    pair_query1592 holo_map049 holo_dim2 holo_nums2 entry_holo2_0085 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30 47 52 68 1 16 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2375 ordered_query3201 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    47 30 52 117 3 2 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2392 ordered_query2062 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0037 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 30 47 35 117 3 8 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3514 ordered_query3184 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0151 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 47 30 35 68 1 18 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3531 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0726 (by decide +kernel) )) scalar063_03)

theorem coefficient_1767_1629 :
    rowColumnCheck integerGrams directData pair1767 1629 = true :=
  row_decoded_column integerGrams directData pair1767 pair1629 1629 pair_query1629.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair1629 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1767 pair1629 35 52 31 48 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1767.permutations
    pair_query1629.permutations (row_hnum_of_cached_queries integerGrams directData pair1767 pair1629 1767 1629 49 2 6 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1767
    pair_query1629 holo_map049 holo_dim2 holo_nums2 entry_holo2_0086 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 31 48 52 76 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2376 ordered_query3268 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    48 31 52 125 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2393 ordered_query2129 mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 31 48 35 125 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3515
    ordered_query3251 mixed_map125 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 48 31 35 76 2 15 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3532 ordered_query2112 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0424
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1767_1665 :
    rowColumnCheck integerGrams directData pair1767 1665 = true :=
  row_decoded_column integerGrams directData pair1767 pair1665 1665 pair_query1665.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair1665 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1767 pair1665 35 52 32 49 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1767.permutations
    pair_query1665.permutations (row_hnum_of_cached_queries integerGrams directData pair1767 pair1665 1767 1665 49 2 6 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1767
    pair_query1665 holo_map049 holo_dim2 holo_nums2 entry_holo2_0087 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 32 49 52 204 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2377 ordered_query3335 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    49 32 52 253 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2394 ordered_query2196 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 32 49 35 253 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3516
    ordered_query3318 mixed_map253 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 49 32 35 204 2 15 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3533 ordered_query2179 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0424
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1767_1700 :
    rowColumnCheck integerGrams directData pair1767 1700 = true :=
  row_decoded_column integerGrams directData pair1767 pair1700 1700 pair_query1700.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair1700 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1767 pair1700 35 52 33 50 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1767.permutations
    pair_query1700.permutations (row_hnum_of_cached_queries integerGrams directData pair1767 pair1700 1767 1700 49 2 6 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1767
    pair_query1700 holo_map049 holo_dim2 holo_nums2 entry_holo2_0088 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 33 50 52 196 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2378 ordered_query3402 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    50 33 52 245 4 2 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2395 ordered_query2263 mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0013 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 33 50 35 245 4 4 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3517
    ordered_query3385 mixed_map245 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 50 33 35 196 2 15 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3534 ordered_query2246 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0424
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1767_1734 :
    rowColumnCheck integerGrams directData pair1767 1734 = true :=
  row_decoded_column integerGrams directData pair1767 pair1734 1734 pair_query1734.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair1734 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1767 pair1734 35 52 34 51 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1767.permutations
    pair_query1734.permutations (row_hnum_of_cached_queries integerGrams directData pair1767 pair1734 1767 1734 49 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1767
    pair_query1734 holo_map049 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34 51 52 64 1 26 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2379 ordered_query3469 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1078 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 51 34 52 113 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2396 ordered_query2330
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 34 51 35 113 3 9 10 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3518 ordered_query3452 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 51 34 35 64 1 28 36 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3535 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1156 (by decide +kernel) )) scalar063_00)

theorem coefficient_1767_1767 :
    rowColumnCheck integerGrams directData pair1767 1767 = true :=
  row_decoded_column integerGrams directData pair1767 pair1767 1767 pair_query1767.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair1767 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1767
    pair1767 35 52 35 52 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1767.permutations pair_query1767.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1767 pair1767 1767 1767 49 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1767 pair_query1767 holo_map049
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 52 52 0 0 35 52 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query3536 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2397 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 52
    35 52 49 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2397 ordered_query2397 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 35 52 35 49 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query3519 ordered_query3519 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 52 35 35 0 0 52 35 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3536 ordered_query2380 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3519 (by decide +kernel) )) scalar063_06)

theorem coefficient_1767_1799 :
    rowColumnCheck integerGrams directData pair1767 1799 = true :=
  row_decoded_column integerGrams directData pair1767 pair1799 1799 pair_query1799.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair1799 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1767 pair1799 35 52 36 53 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1767.permutations
    pair_query1799.permutations (row_hnum_of_cached_queries integerGrams directData pair1767 pair1799 1767 1799 49 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1767
    pair_query1799 holo_map049 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 53 52 4 1 26 38 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query2381 ordered_query3603 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    53 36 52 53 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2398 ordered_query2464 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 36 53 35 53 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885)
    IntegerQuarticData.mixed3 ordered_query3520 ordered_query3586 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 53 36 35 4 1 28 36 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3537 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1156 (by decide +kernel) )) scalar063_00)

theorem coefficient_1767_1842 :
    rowColumnCheck integerGrams directData pair1767 1842 = true :=
  row_decoded_column integerGrams directData pair1767 pair1842 1842 pair_query1842.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair1842 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1767 pair1842 35 52 37 66 0 0 0 0 0 pair_query1767.permutations pair_query1842.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1767 pair1842 1767 1842 49 2 6 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1767 pair_query1842 holo_map049 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    35 37 66 52 101 3 2 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2382 ordered_query4474 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 35 66 37 52 84 2 7 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2411 ordered_query2531 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 37 66 35 84 2 21 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3521 ordered_query4457
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 66 37 35 101 3 14 7 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3550 ordered_query2514 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_1767_2023 :
    rowColumnCheck integerGrams directData pair1767 2023 = true :=
  row_decoded_column integerGrams directData pair1767 pair2023 2023 pair_query2023.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair2023 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1767
    pair2023 35 52 44 65 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1767.permutations pair_query2023.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1767 pair2023 1767 2023 49 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1767 pair_query2023 holo_map049
    holo_dim2 holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 44 65 52 103 3 6 17 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2389 ordered_query4407 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 65 44 52 86 3 6 17 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2410 ordered_query3000 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 44 65 35 86 3 14 12 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3528
    ordered_query4390 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 65 44 35 103 3 14 12
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3549 ordered_query2983 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1767_2044 :
    rowColumnCheck integerGrams directData pair1767 2044 = true :=
  row_decoded_column integerGrams directData pair1767 pair2044 2044 pair_query2044.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair2044 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1767 pair2044 35 52 45 64 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1767.permutations
    pair_query2044.permutations (row_hnum_of_cached_queries integerGrams directData pair1767 pair2044 1767 2044 49 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1767
    pair_query2044 holo_map049 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 45 64 52 71 3 6 17 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2390 ordered_query4340 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    64 45 52 118 3 6 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2409 ordered_query3067 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 45 64 35 118 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3529 ordered_query4323 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 52 64 45 35 71 3 14 12 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3548 ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_1767_2058 :
    rowColumnCheck integerGrams directData pair1767 2058 = true :=
  row_decoded_column integerGrams directData pair1767 pair2058 2058 pair_query2058.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1767 pair2058 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1767 pair2058 35 52 46 57 0 0 0 0 0 pair_query1767.permutations pair_query2058.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1767 pair2058 1767 2058 49 2 6 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1767 pair_query2058 holo_map049 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    35 46 57 52 69 2 7 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2391 ordered_query3871 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0220 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 57 46 52 116 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2402 ordered_query3134 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 46 57 35 116 3 14 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3530 ordered_query3854
    First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 52 57 46 35 69 2 21 16 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3541 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0604 (by decide +kernel) )) scalar065_10)

theorem coefficient_1768_0314 :
    rowColumnCheck integerGrams directData pair1768 314 = true :=
  row_decoded_column integerGrams directData pair1768 pair0314 314 pair_query0314.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1768 pair0314 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1768 pair0314 35 53 4 56 0 0 0 0 0 pair_query1768.permutations pair_query0314.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1768 pair0314 1768 314 53 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1768 pair_query0314 holo_map053 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 4 56
    53 96 2 18 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2349 ordered_query3805 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 56 4 53 85 2 7 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2401 ordered_query0321 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0204 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 4 56 35 85 2 19 16 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3555 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0548 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 56 4 35 96 2 6 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3607 ordered_query0303
    First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) )) scalar065_10)

theorem coefficient_1768_1185 :
    rowColumnCheck integerGrams directData pair1768 1185 = true :=
  row_decoded_column integerGrams directData pair1768 pair1185 1185 pair_query1185.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1768 pair1185 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1768
    pair1185 35 53 20 55 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1768.permutations pair_query1185.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1768 pair1185 1768 1185 53 3 3 6 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1768 pair_query1185 holo_map053
    holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 20 55 53 98 2 26 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2365 ordered_query3738 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 55 20 53 87 3 6 3 18 1
    (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2400 ordered_query1393 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0111
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 20 55 35 87 3 10 12 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3571 ordered_query3720
    mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 55 20 35 98 2 6 23 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3606 ordered_query1375 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0191 (by decide +kernel) )) scalar056_06)

theorem coefficient_1768_1485 :
    rowColumnCheck integerGrams directData pair1768 1485 = true :=
  row_decoded_column integerGrams directData pair1768 pair1485 1485 pair_query1485.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1768 pair1485 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1768 pair1485 35 53 27 54 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1768.permutations
    pair_query1485.permutations (row_hnum_of_cached_queries integerGrams directData pair1768 pair1485 1768 1485 53 3 3 5 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1768
    pair_query1485 holo_map053 holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 27 54 53 66 2 26 15 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2372 ordered_query3671 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    54 27 53 119 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2399 ordered_query1862 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 27 54 35 119 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3578 ordered_query3653 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53
    54 27 35 66 2 6 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3605 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0191 (by decide +kernel) )) scalar056_02)

theorem coefficient_1768_1596 :
    rowColumnCheck integerGrams directData pair1768 1596 = true :=
  row_decoded_column integerGrams directData pair1768 pair1596 1596 pair_query1596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1768 pair1596 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1768 pair1596 35 53 30 51 0 0 0 0 0 pair_query1768.permutations pair_query1596.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1768 pair1596 1768 1596 53 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1768 pair_query1596 holo_map053 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 30
    51 53 68 1 16 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2375 ordered_query3470 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0668 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 51 30 53 113 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2396 ordered_query2063 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 30 51 35 113 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3581 ordered_query3452
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 51 30 35 68 1 38 6 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3602 ordered_query2045 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1526 (by decide +kernel) )) scalar065_10)

theorem coefficient_1768_1730 :
    rowColumnCheck integerGrams directData pair1768 1730 = true :=
  row_decoded_column integerGrams directData pair1768 pair1730 1730 pair_query1730.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1768 pair1730 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1768 pair1730 35 53 34 47 0 0 0 0 0 pair_query1768.permutations pair_query1730.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1768 pair1730 1768 1730 53 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1768 pair_query1730 holo_map053 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 34
    47 53 64 1 26 8 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2379 ordered_query3202 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1048 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 47 34 53 117 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2392 ordered_query2331 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 34 47 35 117 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3585 ordered_query3184
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 47 34 35 64 1 18 36 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3598 ordered_query2313 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0756 (by decide +kernel) )) scalar065_10)

theorem coefficient_1768_1768 :
    rowColumnCheck integerGrams directData pair1768 1768 = true :=
  row_decoded_column integerGrams directData pair1768 pair1768 1768 pair_query1768.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1768 pair1768 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1768
    pair1768 35 53 35 53 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1768.permutations pair_query1768.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1768 pair1768 1768 1768 53 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1768 pair_query1768 holo_map053
    holo_dim3 holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 53 53 0 0 35 53 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query3604 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2398 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 53
    35 53 53 3 3 3 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2398 ordered_query2398 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 35 53 35 53 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query3586 ordered_query3586 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 53 35 35 0 0 53 35 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3604 ordered_query2380 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3586 (by decide +kernel) )) scalar056_13)

theorem coefficient_1768_1798 :
    rowColumnCheck integerGrams directData pair1768 1798 = true :=
  row_decoded_column integerGrams directData pair1768 pair1798 1798 pair_query1798.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1768 pair1798 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1768
    pair1798 35 53 36 52 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1768.permutations pair_query1798.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1768 pair1798 1768 1798 53 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1768 pair_query1798 holo_map053
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 36 52 53 4 1 26 28 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query2381 ordered_query3537 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 52 36 53 49 2 6 7 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2397 ordered_query2465 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 36 52 35 49 2 16 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3587
    ordered_query3519 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 52 36 35 4 1 38 36 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3603 ordered_query2447 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1556
    (by decide +kernel) )) scalar036_01)

theorem coefficient_1768_1952 :
    rowColumnCheck integerGrams directData pair1768 1952 = true :=
  row_decoded_column integerGrams directData pair1768 pair1952 1952 pair_query1952.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1768 pair1952 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1768
    pair1952 35 53 41 66 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1768.permutations pair_query1952.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1768 pair1952 1768 1952 53 3 3 7 9 1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1768 pair_query1952 holo_map053
    holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 41 66 53 97 3 3 17 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query2386 ordered_query4475 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 66
    41 53 84 2 7 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2411 ordered_query2800 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 41 66 35 84 2 23 16 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3592 ordered_query4457 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0660 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 66 41 35 97 3 14 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3617 ordered_query2782 First066Data.first066_mixed_map097
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_05)

theorem coefficient_1768_2062 :
    rowColumnCheck integerGrams directData pair1768 2062 = true :=
  row_decoded_column integerGrams directData pair1768 pair2062 2062 pair_query2062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1768 pair2062 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1768 pair2062 35 53 46 61 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1768.permutations
    pair_query2062.permutations (row_hnum_of_cached_queries integerGrams directData pair1768 pair2062 1768 2062 53 3 3 8 9 1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1768
    pair_query2062 holo_map053 holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 46 61 53 69 2 7 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2391 ordered_query4140 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0222 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    61 46 53 112 3 3 17 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2406 ordered_query3135 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 53 46 61 35 112 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3597 ordered_query4122 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 53 61 46 35 69 2 23 16 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3612 ordered_query3117 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0660 (by decide +kernel) )) scalar056_02)

theorem coefficient_1769_0555 :
    rowColumnCheck integerGrams directData pair1769 555 = true :=
  row_decoded_column integerGrams directData pair1769 pair0555 555 pair_query0555.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1769 pair0555 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1769 pair0555 35 54 8 55 0 0 0 0 0 pair_query1769.permutations pair_query0555.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1769 pair0555 1769 555 119 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1769 pair_query0555 holo_map119 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    8 55 54 32 1 15 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2353 ordered_query3739 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0628 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 55 8 54 87 3 6 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2400 ordered_query0590 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 8 55 35 87 3 11 12 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3626 ordered_query3720 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 55 8 35 32 1 38 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3673 ordered_query0571
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1525 (by decide +kernel) )) scalar065_10)

theorem coefficient_1769_1232 :
    rowColumnCheck integerGrams directData pair1769 1232 = true :=
  row_decoded_column integerGrams directData pair1769 pair1232 1232 pair_query1232.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1769 pair1232 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1769
    pair1232 35 54 21 56 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1769.permutations pair_query1232.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1769 pair1232 1769 1232 119 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1769 pair_query1232
    holo_map119 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 21 56 54 34 1 35 38 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query2366 ordered_query3806 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1438 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 56 21 54 85 2 7 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2401 ordered_query1461 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 21 56 35 85 2 14 16 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3639 ordered_query3787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0408 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54
    56 21 35 34 1 28 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3674 ordered_query1442 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1145 (by decide +kernel) )) scalar036_01)

theorem coefficient_1769_1317 :
    rowColumnCheck integerGrams directData pair1769 1317 = true :=
  row_decoded_column integerGrams directData pair1769 pair1317 1317 pair_query1317.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1769 pair1317 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1769 pair1317 35 54 23 52 0 0 0 0 0 pair_query1769.permutations pair_query1317.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1769 pair1317 1769 1317 119 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1769 pair_query1317 holo_map119 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    23 52 54 70 2 25 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2368 ordered_query3538 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0706 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 52 23 54 49 2 6 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2397 ordered_query1595 First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 23 52 35 49 2 19 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3641 ordered_query3519
    First066Data.first066_mixed_map049 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 52 23 35 70 2 15 20 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3670 ordered_query1576 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0440 (by decide +kernel) )) scalar065_10)

theorem coefficient_1769_1484 :
    rowColumnCheck integerGrams directData pair1769 1484 = true :=
  row_decoded_column integerGrams directData pair1769 pair1484 1484 pair_query1484.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1769 pair1484 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1769 pair1484 35 54 27 53 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1769.permutations
    pair_query1484.permutations (row_hnum_of_cached_queries integerGrams directData pair1769 pair1484 1769 1484 119 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1769
    pair_query1484 holo_map119 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 27 53 54 66 2 26 6 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2372 ordered_query3605 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    53 27 54 53 3 3 5 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2398 ordered_query1863 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 27 53 35 53 3 13 10 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3645 ordered_query3586 First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 53 27 35 66 2 15 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3671 ordered_query1844 mixed_map066 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0443 (by decide +kernel) )) scalar056_02)

theorem coefficient_1769_1517 :
    rowColumnCheck integerGrams directData pair1769 1517 = true :=
  row_decoded_column integerGrams directData pair1769 pair1517 1517 pair_query1517.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1769 pair1517 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1769 pair1517 35 54 28 47 0 0 0 0 0 pair_query1769.permutations pair_query1517.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1769 pair1517 1769 1517 119 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1769 pair_query1517 holo_map119 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    28 47 54 2 1 35 8 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2373 ordered_query3203 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1408 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 47 28 54 117 3 2 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2392 ordered_query1930 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 28 47 35 117 3 13 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3646 ordered_query3184
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 47 28 35 2 1 18 25 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3665 ordered_query1911 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0745 (by decide +kernel) )) scalar065_10)

theorem coefficient_1769_1559 :
    rowColumnCheck integerGrams directData pair1769 1559 = true :=
  row_decoded_column integerGrams directData pair1769 pair1559 1559 pair_query1559.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1769 pair1559 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1769
    pair1559 35 54 29 51 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1769.permutations pair_query1559.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1769 pair1559 1769 1559 119 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1769 pair_query1559
    holo_map119 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 29 51 54 6 2 26 6 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2374 ordered_query3471 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0734 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 51 29 54 113 3 3 5 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2396 ordered_query1997 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 29 51 35 113 3 13 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3647
    ordered_query3452 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 51 29 35 6 2 15 23 28
    1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3669 ordered_query1978 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0443
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1769_1769 :
    rowColumnCheck integerGrams directData pair1769 1769 = true :=
  row_decoded_column integerGrams directData pair1769 pair1769 1769 pair_query1769.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1769 pair1769 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1769
    pair1769 35 54 35 54 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1769.permutations pair_query1769.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1769 pair1769 1769 1769 119 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1769 pair_query1769 holo_map119
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 35 54 54 0 0 35 54 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2380 ordered_query3672 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2399 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 54
    35 54 119 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2399 ordered_query2399 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 35 54 35 119 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3653
    ordered_query3653 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 54 35 35 0 0 54 35 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3672 ordered_query2380 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3653 (by decide +kernel) )) scalar056_13)

theorem coefficient_1769_1976 :
    rowColumnCheck integerGrams directData pair1769 1976 = true :=
  row_decoded_column integerGrams directData pair1769 pair1976 1976 pair_query1976.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1769 pair1976 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1769 pair1976 35 54 42 65 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1769.permutations
    pair_query1976.permutations (row_hnum_of_cached_queries integerGrams directData pair1769 pair1976 1769 1976 119 3 6 7 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1769
    pair_query1976 holo_map119 holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 42 65 54 33 2 6 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2387 ordered_query4409 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 35 65 42 54 86 3 6 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2410 ordered_query2868 First066Data.first066_mixed_map086
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 42 65 35 86 3 15 12 18 (-1) 1 23290947369021169875057275970
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3660 ordered_query4390 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 54 65 42 35 33 2 23 15 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3683 ordered_query2849
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) )) scalar056_02)

theorem coefficient_1769_2042 :
    rowColumnCheck integerGrams directData pair1769 2042 = true :=
  row_decoded_column integerGrams directData pair1769 pair2042 2042 pair_query2042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1769 pair2042 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1769
    pair2042 35 54 45 62 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1769.permutations pair_query2042.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1769 pair2042 1769 2042 119 3 6 8 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1769 pair_query2042
    holo_map119 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 45 62 54 71 3 6 16 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query2390 ordered_query4208 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35
    62 45 54 48 2 6 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2407 ordered_query3069 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0194 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 54 45 62 35 48 2 23 15 28 1 1 2556943669287072203584182165 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3663 ordered_query4189 First066Data.first066_mixed_map048 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 54 62 45 35 71 3 15 12 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3680 ordered_query3050 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_05)

theorem coefficient_1770_0554 :
    rowColumnCheck integerGrams directData pair1770 554 = true :=
  row_decoded_column integerGrams directData pair1770 pair0554 554 pair_query0554.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1770 pair0554 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1770 pair0554 35 55 8 54 0 0 0 0 0 pair_query1770.permutations pair_query0554.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1770 pair0554 1770 554 87 3 6 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1770 pair_query0554 holo_map087 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 35 8 54
    55 32 1 15 38 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2353 ordered_query3673 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0638 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 35 54 8 55 119 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2399 ordered_query0591 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 8 54 35 119 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3693 ordered_query3653 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 55 54 8 35 32 1 28 5 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query3739 ordered_query0571
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1125 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
