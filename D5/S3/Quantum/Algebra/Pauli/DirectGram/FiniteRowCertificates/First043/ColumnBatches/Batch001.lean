/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043/ColumnBatches/Batch001.coefficient_1980_1251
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.CachedPart01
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

theorem coefficient_1980_1251 :
    rowColumnCheck integerGrams directData pair1980 1251 = true :=
  row_decoded_column integerGrams directData pair1980 pair1251 1251 pair_query1251.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1980 pair1251 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1980 pair1251 43 45 22 30 0 0 0 0 0 pair_query1980.permutations pair_query1251.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1980 pair1251 1980 1251 98 2 5 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1980 pair_query1251 holo_map098 holo_dim2 holo_nums2 entry_holo2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    43 22 30 45 3 2 16 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2903 ordered_query2055 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0457 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 30 22 45 97 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2911 ordered_query1519 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 22 30 43 97 3 12 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3037 ordered_query2053
    First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 30 22 43 3 2 18 7 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3045 ordered_query1517 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0511 (by decide +kernel) )) scalar065_10)

theorem coefficient_1980_1980 :
    rowColumnCheck integerGrams directData pair1980 1980 = true :=
  row_decoded_column integerGrams directData pair1980 pair1980 1980 pair_query1980.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1980 pair1980 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1980
    pair1980 43 45 43 45 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1980.permutations pair_query1980.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1980 pair1980 1980 1980 98 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1980 pair_query1980 holo_map098
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 45 45 0 0 43 45 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2924 ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2926 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 45
    43 45 98 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2926 ordered_query2926 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 43 45 43 98 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3058
    ordered_query3058 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 45 43 43 0 0 45 43 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3060 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3058 (by decide +kernel) )) scalar063_06)

theorem coefficient_1980_2175 :
    rowColumnCheck integerGrams directData pair1980 2175 = true :=
  row_decoded_column integerGrams directData pair1980 pair2175 2175 pair_query2175.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1980 pair2175 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1980 pair2175 43 45 53 55 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1980.permutations
    pair_query2175.permutations (row_hnum_of_cached_queries integerGrams directData pair1980 pair2175 1980 2175 98 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1980
    pair_query2175 holo_map098 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 53 55 45 16 1 36 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2934 ordered_query3730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1468 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 55 53 45 114 3 16 14 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2936 ordered_query3596
    First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 53 55 43 114 3 17 15 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3068 ordered_query3728 First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 55 53 43 16 1 38 26 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3070 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1546 (by decide +kernel) )) scalar063_00)

theorem coefficient_1980_2270 :
    rowColumnCheck integerGrams directData pair1980 2270 = true :=
  row_decoded_column integerGrams directData pair1980 pair2270 2270 pair_query2270.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1980 pair2270 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1980 pair2270 43 45 63 65 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1980.permutations
    pair_query2270.permutations (row_hnum_of_cached_queries integerGrams directData pair1980 pair2270 1980 2270 98 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1980
    pair_query2270 holo_map098 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 63 65 45 17 1 26 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2944 ordered_query4400 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1078 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 65 63 45 115 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2946 ordered_query4266 mixed_map115
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 63 65 43 115 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3078 ordered_query4398 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 45 65 63 43 17 1 28 36 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3080 ordered_query4264
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1156 (by decide +kernel) )) scalar063_00)

theorem coefficient_1981_0036 :
    rowColumnCheck integerGrams directData pair1981 36 = true :=
  row_decoded_column integerGrams directData pair1981 pair0036 36 pair_query0036.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair0036 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1981 pair0036 43 46 0 36 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1981.permutations
    pair_query0036.permutations (row_hnum_of_cached_queries integerGrams directData pair1981 pair0036 1981 36 96 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1981
    pair_query0036 holo_map096 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 0 36 46 65 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2881 ordered_query2458 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    36 0 46 33 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2917 ordered_query0046 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 0 36 43 33 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3082 ordered_query2455 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 36 0 43 65 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3118 ordered_query0043 mixed_map065 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_1981_0293 :
    rowColumnCheck integerGrams directData pair1981 293 = true :=
  row_decoded_column integerGrams directData pair1981 pair0293 293 pair_query0293.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair0293 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1981 pair0293 43 46 4 35 0 0 0 0 0 pair_query1981.permutations pair_query0293.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1981 pair0293 1981 293 96 2 5 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1981 pair_query0293 holo_map096 holo_dim2 holo_nums2 entry_holo2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    4 35 46 69 2 19 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2885 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 35 4 46 37 3 10 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2916 ordered_query0314 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 4 35 43 37 3 11 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3086 ordered_query2388
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 35 4 43 69 2 16 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3117 ordered_query0311 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_1981_0534 :
    rowColumnCheck integerGrams directData pair1981 534 = true :=
  row_decoded_column integerGrams directData pair1981 pair0534 534 pair_query0534.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair0534 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1981 pair0534 43 46 8 34 0 0 0 0 0 pair_query1981.permutations pair_query0534.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1981 pair0534 1981 534 96 2 5 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1981 pair_query0534 holo_map096 holo_dim2 holo_nums2 entry_holo2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    8 34 46 5 2 19 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2889 ordered_query2324 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 34 8 46 101 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2915 ordered_query0582 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 8 34 43 101 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3090 ordered_query2321
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 34 8 43 5 2 16 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3116 ordered_query0579 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_1981_0756 :
    rowColumnCheck integerGrams directData pair1981 756 = true :=
  row_decoded_column integerGrams directData pair1981 pair0756 756 pair_query0756.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair0756 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1981 pair0756 43 46 12 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1981.permutations
    pair_query0756.permutations (row_hnum_of_cached_queries integerGrams directData pair1981 pair0756 1981 756 96 2 5 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1981
    pair_query0756 holo_map096 holo_dim2 holo_nums2 entry_holo2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 12 30 46 1 1 16 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2893 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0649 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 43 30 12 46 97 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2911 ordered_query0850 First066Data.first066_mixed_map097
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 12 30 43 97 3 11 1 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3094 ordered_query2053 First066Data.first066_mixed_map097 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 30 12 43 1 1 19 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3112 ordered_query0847 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0766 (by decide +kernel) )) scalar063_03)

theorem coefficient_1981_0811 :
    rowColumnCheck integerGrams directData pair1981 811 = true :=
  row_decoded_column integerGrams directData pair1981 pair0811 811 pair_query0811.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair0811 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1981 pair0811 43 46 13 31 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1981.permutations
    pair_query0811.permutations (row_hnum_of_cached_queries integerGrams directData pair1981 pair0811 1981 811 96 2 5 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1981
    pair_query0811 holo_map096 holo_dim2 holo_nums2 entry_holo2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 13 31 46 9 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2894 ordered_query2123 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    31 13 46 105 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2912 ordered_query0917 mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 13 31 43 105 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3095
    ordered_query2120 mixed_map105 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 31 13 43 9 2 16 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3113 ordered_query0914 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0452
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1981_0865 :
    rowColumnCheck integerGrams directData pair1981 865 = true :=
  row_decoded_column integerGrams directData pair1981 pair0865 865 pair_query0865.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair0865 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1981 pair0865 43 46 14 32 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1981.permutations
    pair_query0865.permutations (row_hnum_of_cached_queries integerGrams directData pair1981 pair0865 1981 865 96 2 5 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1981
    pair_query0865 holo_map096 holo_dim2 holo_nums2 entry_holo2_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 14 32 46 137 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2895 ordered_query2190 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    32 14 46 233 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2913 ordered_query0984 mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 14 32 43 233 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3096
    ordered_query2187 mixed_map233 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 32 14 43 137 2 16 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3114 ordered_query0981 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0452
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1981_0918 :
    rowColumnCheck integerGrams directData pair1981 918 = true :=
  row_decoded_column integerGrams directData pair1981 pair0918 918 pair_query0918.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair0918 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1981 pair0918 43 46 15 33 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1981.permutations
    pair_query0918.permutations (row_hnum_of_cached_queries integerGrams directData pair1981 pair0918 1981 918 96 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1981
    pair_query0918 holo_map096 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 15 33 46 129 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2896 ordered_query2257 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    33 15 46 225 4 4 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2914 ordered_query1051 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 15 33 43 225 4 5 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3097
    ordered_query2254 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 33 15 43 129 2 16 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3115 ordered_query1048 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0452
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1981_0965 :
    rowColumnCheck integerGrams directData pair1981 965 = true :=
  row_decoded_column integerGrams directData pair1981 pair0965 965 pair_query0965.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair0965 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1981 pair0965 43 46 16 29 0 0 0 0 0 pair_query1981.permutations pair_query0965.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1981 pair0965 1981 965 96 2 5 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1981 pair_query0965 holo_map096 holo_dim2 holo_nums2 entry_holo2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    16 29 46 67 3 8 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2897 ordered_query1989 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 29 16 46 35 2 16 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2910 ordered_query1118 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 16 29 43 35 2 19 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3098 ordered_query1986
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 29 16 43 67 3 13 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3111 ordered_query1115 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_1981_1158 :
    rowColumnCheck integerGrams directData pair1981 1158 = true :=
  row_decoded_column integerGrams directData pair1981 pair1158 1158 pair_query1158.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair1158 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1981 pair1158 43 46 20 28 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1981.permutations
    pair_query1158.permutations (row_hnum_of_cached_queries integerGrams directData pair1981 pair1158 1981 1158 96 2 5 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1981
    pair_query1158 holo_map096 holo_dim2 holo_nums2 entry_holo2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 20 28 46 71 3 10 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2901 ordered_query1922 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    28 20 46 39 3 10 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2909 ordered_query1386 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 20 28 43 39 3 13 3 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3102
    ordered_query1919 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 28 20 43 71 3 13 3 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3110 ordered_query1383 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1981_1203 :
    rowColumnCheck integerGrams directData pair1981 1203 = true :=
  row_decoded_column integerGrams directData pair1981 pair1203 1203 pair_query1203.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair1203 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1981
    pair1203 43 46 21 27 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1981.permutations pair_query1203.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1981 pair1203 1981 1203 96 2 5 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1981 pair_query1203 holo_map096
    holo_dim2 holo_nums2 entry_holo2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 21 27 46 7 3 10 5 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2902 ordered_query1855 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 27 21 46 103 3 10 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2908 ordered_query1453 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 21 27 43 103 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3103 ordered_query1852
    mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 27 21 43 7 3 13 3 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3109 ordered_query1450 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) )) scalar063_01)

theorem coefficient_1981_1244 :
    rowColumnCheck integerGrams directData pair1981 1244 = true :=
  row_decoded_column integerGrams directData pair1981 pair1244 1244 pair_query1244.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair1244 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1981 pair1244 43 46 22 23 0 0 0 0 0 pair_query1981.permutations pair_query1244.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1981 pair1244 1981 1244 96 2 5 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1981 pair_query1244 holo_map096 holo_dim2 holo_nums2 entry_holo2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    43 22 23 46 3 2 16 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2903 ordered_query1587 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 23 22 46 99 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2904 ordered_query1520 mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 22 23 43 99 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3104 ordered_query1584 mixed_map099 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 23 22 43 3 2 19 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3105 ordered_query1517
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )) scalar065_10)

theorem coefficient_1981_1981 :
    rowColumnCheck integerGrams directData pair1981 1981 = true :=
  row_decoded_column integerGrams directData pair1981 pair1981 1981 pair_query1981.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair1981 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1981
    pair1981 43 46 43 46 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1981.permutations pair_query1981.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1981 pair1981 1981 1981 96 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1981 pair_query1981 holo_map096
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 46 46 0 0 43 46 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2924 ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2927 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 46
    43 46 96 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2927 ordered_query2927 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 43 46 43 96 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query3125 ordered_query3125 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 46 43 43 0 0 46 43 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3128 ordered_query2924 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3125 (by decide +kernel) )) scalar063_06)

theorem coefficient_1981_2176 :
    rowColumnCheck integerGrams directData pair1981 2176 = true :=
  row_decoded_column integerGrams directData pair1981 pair2176 2176 pair_query2176.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair2176 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1981 pair2176 43 46 53 56 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1981.permutations
    pair_query2176.permutations (row_hnum_of_cached_queries integerGrams directData pair1981 pair2176 1981 2176 96 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1981
    pair_query2176 holo_map096 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 53 56 46 16 1 36 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2934 ordered_query3798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1469 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 56 53 46 112 3 16 14 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2937 ordered_query3597
    First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 53 56 43 112 3 17 15 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3135 ordered_query3795 First066Data.first066_mixed_map112 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 56 53 43 16 1 39 26 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3138 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1586 (by decide +kernel) )) scalar063_00)

theorem coefficient_1981_2271 :
    rowColumnCheck integerGrams directData pair1981 2271 = true :=
  row_decoded_column integerGrams directData pair1981 pair2271 2271 pair_query2271.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1981 pair2271 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1981 pair2271 43 46 63 66 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1981.permutations
    pair_query2271.permutations (row_hnum_of_cached_queries integerGrams directData pair1981 pair2271 1981 2271 96 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1981
    pair_query2271 holo_map096 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 63 66 46 17 1 26 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2944 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1079 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 66 63 46 113 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2947 ordered_query4267
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 63 66 43 113 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3145 ordered_query4465 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 66 63 43 17 1 29 36 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3148 ordered_query4264 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1196 (by decide +kernel) )) scalar063_00)

theorem coefficient_1982_0063 :
    rowColumnCheck integerGrams directData pair1982 63 = true :=
  row_decoded_column integerGrams directData pair1982 pair0063 63 pair_query0063.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair0063 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1982 pair0063 43 47 0 63 0 0 0 0 0 pair_query1982.permutations pair_query0063.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1982 pair0063 1982 63 80 2 10 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1982 pair_query0063 holo_map080 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    0 63 47 65 2 17 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2881 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 63 0 47 17 1 26 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2944 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1040 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 63 43 17 1 10 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query4264
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0436 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 63 0 43 65 2 20 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3212 ordered_query0043 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) )) scalar065_10)

theorem coefficient_1982_0320 :
    rowColumnCheck integerGrams directData pair1982 320 = true :=
  row_decoded_column integerGrams directData pair1982 pair0320 320 pair_query0320.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair0320 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1982 pair0320 43 47 4 62 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query1982.permutations
    pair_query0320.permutations (row_hnum_of_cached_queries integerGrams directData pair1982 pair0320 1982 320 80 2 10 9 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1982
    pair_query0320 holo_map080 holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 4 62 47 69 2 19 25 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query2885 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    62 4 47 21 2 23 1 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2943 ordered_query0315 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0645 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 4 62 43 21 2 10 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3153
    ordered_query4197 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 62 4 43 69 2 20 8 28 1 (-1)
    34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3211 ordered_query0311 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568
    (by decide +kernel) )) scalar056_03)

theorem coefficient_1982_0561 :
    rowColumnCheck integerGrams directData pair1982 561 = true :=
  row_decoded_column integerGrams directData pair1982 pair0561 561 pair_query0561.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair0561 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1982
    pair0561 43 47 8 61 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query1982.permutations pair_query0561.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1982 pair0561 1982 561 80 2 10 8 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1982 pair_query0561
    holo_map080 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 8 61 47 5 2 19 25 28 1 1 34242231940427512342629963675 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query2889 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    61 8 47 85 2 23 1 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2942 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0645 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 61 43 85 2 10 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3157
    ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 61 8 43 5 2 20 8 28 1 1
    34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3210 ordered_query0579 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568
    (by decide +kernel) )) scalar056_08)

theorem coefficient_1982_0783 :
    rowColumnCheck integerGrams directData pair1982 783 = true :=
  row_decoded_column integerGrams directData pair1982 pair0783 783 pair_query0783.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair0783 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1982 pair0783 43 47 12 57 0 0 0 0 0 pair_query1982.permutations pair_query0783.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1982 pair0783 1982 783 80 2 10 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1982 pair_query0783 holo_map080 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    12 57 47 1 1 16 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2893 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0670 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 57 12 47 81 2 21 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2938 ordered_query0851 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0589 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 12 57 43 81 2 10 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3161 ordered_query3862 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 12 43 1 1 20 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3206 ordered_query0847
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0806 (by decide +kernel) )) scalar065_10)

theorem coefficient_1982_0838 :
    rowColumnCheck integerGrams directData pair1982 838 = true :=
  row_decoded_column integerGrams directData pair1982 pair0838 838 pair_query0838.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair0838 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1982 pair0838 43 47 13 58 0 0 0 0 0 pair_query1982.permutations pair_query0838.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1982 pair0838 1982 838 80 2 10 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1982 pair_query0838 holo_map080 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    13 58 47 9 2 13 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2894 ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 58 13 47 89 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2939 ordered_query0918 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 13 58 43 89 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3162 ordered_query3929 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 58 13 43 9 2 20 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3207 ordered_query0914 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )) scalar065_10)

theorem coefficient_1982_0892 :
    rowColumnCheck integerGrams directData pair1982 892 = true :=
  row_decoded_column integerGrams directData pair1982 pair0892 892 pair_query0892.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair0892 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1982 pair0892 43 47 14 59 0 0 0 0 0 pair_query1982.permutations pair_query0892.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1982 pair0892 1982 892 80 2 10 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1982 pair_query0892 holo_map080 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    14 59 47 137 2 13 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2895 ordered_query4000 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 59 14 47 217 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2940 ordered_query0985 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 14 59 43 217 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3163 ordered_query3996 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 59 14 43 137 2 20 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3208 ordered_query0981 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )) scalar065_10)

theorem coefficient_1982_0945 :
    rowColumnCheck integerGrams directData pair1982 945 = true :=
  row_decoded_column integerGrams directData pair1982 pair0945 945 pair_query0945.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair0945 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1982 pair0945 43 47 15 60 0 0 0 0 0 pair_query1982.permutations pair_query0945.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1982 pair0945 1982 945 80 2 10 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1982 pair_query0945 holo_map080 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    15 60 47 129 2 13 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2896 ordered_query4067 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 60 15 47 209 3 15 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2941 ordered_query1052 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0272 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 15 60 43 209 3 7 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3164 ordered_query4063 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 60 15 43 129 2 20 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3209 ordered_query1048 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )) scalar065_10)

theorem coefficient_1982_1285 :
    rowColumnCheck integerGrams directData pair1982 1285 = true :=
  row_decoded_column integerGrams directData pair1982 pair1285 1285 pair_query1285.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair1285 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1982 pair1285 43 47 22 64 0 0 0 0 0 pair_query1982.permutations pair_query1285.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1982 pair1285 1982 1285 80 2 10 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1982 pair_query1285 holo_map080 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    43 22 64 47 3 2 16 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2903 ordered_query4335 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 64 22 47 83 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2945 ordered_query1521 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 22 64 43 83 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3171 ordered_query4331 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 64 22 43 3 2 20 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3213 ordered_query1517
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )) scalar065_10)

theorem coefficient_1982_1573 :
    rowColumnCheck integerGrams directData pair1982 1573 = true :=
  row_decoded_column integerGrams directData pair1982 pair1573 1573 pair_query1573.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair1573 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1982 pair1573 43 47 29 65 0 0 0 0 0 pair_query1982.permutations pair_query1573.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1982 pair1573 1982 1573 80 2 10 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1982 pair_query1573 holo_map080 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    43 29 65 47 35 2 16 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2910 ordered_query4402 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 65 29 47 115 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2946 ordered_query1990 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 29 65 43 115 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3178 ordered_query4398 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 65 29 43 35 2 20 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3214 ordered_query1986
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )) scalar065_10)

theorem coefficient_1982_1812 :
    rowColumnCheck integerGrams directData pair1982 1812 = true :=
  row_decoded_column integerGrams directData pair1982 pair1812 1812 pair_query1812.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair1812 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1982 pair1812 43 47 36 66 0 0 0 0 0 pair_query1982.permutations pair_query1812.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1982 pair1812 1982 1812 80 2 10 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1982 pair_query1812 holo_map080 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    43 36 66 47 33 2 16 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2917 ordered_query4469 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0473 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 43 66 36 47 113 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2947 ordered_query2459 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 36 66 43 113 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3185 ordered_query4465
    First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 66 36 43 33 2 20 7 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3215 ordered_query2455 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0567 (by decide +kernel) )) scalar065_10)

theorem coefficient_1982_1829 :
    rowColumnCheck integerGrams directData pair1982 1829 = true :=
  row_decoded_column integerGrams directData pair1982 pair1829 1829 pair_query1829.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair1829 23865452385123749400000000000 0 4 ((-184442809528552495319483134050) +
    (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1982 pair1829 43 47 37 53 (-184442809528552495319483134050) 56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365 pair_query1982.permutations
    pair_query1829.permutations (row_hnum_of_cached_queries integerGrams directData pair1982 pair1829 1982 1829 80 2 10 11 14 (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050) _ _ IntegerQuarticData.holo2
    pair_query1982 pair_query1829 holo_map080 holo_dim2 holo_nums2 entry_holo2_0151 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 53 47 64 1 17 18 40 1 1 56544334180757666293273558335
    56544334180757666293273558335 IntegerQuarticData.mixed1 ordered_query2918 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0698 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 53 37 47 16 1 36 30 40 (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query2934 ordered_query2526
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1470 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 37 53 43 16 1 20 26 40 (-1) (-1)
    (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1 ordered_query3186 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0826 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 37 43 64 1 8 7 40 1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1 ordered_query3202
    ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0327 (by decide +kernel) )) scalar056_09)

theorem coefficient_1982_1938 :
    rowColumnCheck integerGrams directData pair1982 1938 = true :=
  row_decoded_column integerGrams directData pair1982 pair1938 1938 pair_query1938.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair1938 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1982 pair1938 43 47 41 52 0 0 0 0 0 pair_query1982.permutations pair_query1938.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1982 pair1938 1982 1938 80 2 10 12 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1982 pair_query1938 holo_map080 holo_dim2 holo_nums2 entry_holo2_0152 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    43 41 52 47 68 1 37 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2922 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1498 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 52 41 47 20 2 27 25 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2933 ordered_query2794 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 41 52 43 20 2 20 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3190 ordered_query3527
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 41 43 68 1 8 27 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3201 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0347 (by decide +kernel) )) scalar065_10)

theorem coefficient_1982_1962 :
    rowColumnCheck integerGrams directData pair1982 1962 = true :=
  row_decoded_column integerGrams directData pair1982 pair1962 1962 pair_query1962.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair1962 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1982 pair1962 43 47 42 51 0 0 0 0 0 pair_query1982.permutations pair_query1962.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1982 pair1962 1982 1962 80 2 10 13 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1982 pair_query1962 holo_map080 holo_dim2 holo_nums2 entry_holo2_0153 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    43 42 51 47 4 1 37 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2923 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1498 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 51 42 47 84 2 27 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2932 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0781 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 51 43 84 2 20 22 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query3460
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0582 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 42 43 4 1 8 27 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3200 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0347 (by decide +kernel) )) scalar065_10)

theorem coefficient_1982_1982 :
    rowColumnCheck integerGrams directData pair1982 1982 = true :=
  row_decoded_column integerGrams directData pair1982 pair1982 1982 pair_query1982.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1982 pair1982 23865452385123749400000000000 16 4 (189990869593946265238772052675 +
    ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1982 pair1982 43 47 43 47 189990869593946265238772052675 (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980) pair_query1982.permutations
    pair_query1982.permutations (row_hnum_of_cached_queries integerGrams directData pair1982 pair1982 1982 1982 80 2 10 10 14 (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675 _ _ IntegerQuarticData.holo2
    pair_query1982 pair_query1982 holo_map080 holo_dim2 holo_nums2 entry_holo2_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 47 47 0 0 43 47 67 1 1 (-15543278036608574194811848980)
    (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query2924 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2928 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 47 43 47 80 2 25 25 28 (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2 ordered_query2928 ordered_query2928
    First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 43 47 43 80 2 20 20 28 (-1) (-1)
    63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2 ordered_query3192 ordered_query3192 First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0580 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 47 43 43 0 0 47 43 67 1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0 ordered_query3196
    ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3192 (by decide +kernel) )) scalar056_14)

theorem coefficient_1983_0129 :
    rowColumnCheck integerGrams directData pair1983 129 = true :=
  row_decoded_column integerGrams directData pair1983 pair0129 129 pair_query0129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1983 pair0129 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1983 pair0129 43 48 1 63 0 0 0 0 0 pair_query1983.permutations pair_query0129.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1983 pair0129 1983 129 88 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1983 pair_query0129 holo_map088 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 1
    63 48 73 3 11 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2882 ordered_query4269 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 63 1 48 17 1 26 1 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2944 ordered_query0115 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 1 63 43 17 1 11 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3217 ordered_query4264
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0476 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 63 1 43 73 3 14 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3279 ordered_query0110 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) )) scalar065_10)

theorem coefficient_1983_0382 :
    rowColumnCheck integerGrams directData pair1983 382 = true :=
  row_decoded_column integerGrams directData pair1983 pair0382 382 pair_query0382.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1983 pair0382 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1983 pair0382 43 48 5 62 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1983.permutations
    pair_query0382.permutations (row_hnum_of_cached_queries integerGrams directData pair1983 pair0382 1983 382 88 3 7 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1983
    pair_query0382 holo_map088 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 5 62 48 77 3 13 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2886 ordered_query4202 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    62 5 48 21 2 23 2 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2943 ordered_query0383 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 5 62 43 21 2 11 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3221
    ordered_query4197 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 62 5 43 77 3 14 5 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3278 ordered_query0378 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1983_0619 :
    rowColumnCheck integerGrams directData pair1983 619 = true :=
  row_decoded_column integerGrams directData pair1983 pair0619 619 pair_query0619.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1983 pair0619 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1983
    pair0619 43 48 9 61 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1983.permutations pair_query0619.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1983 pair0619 1983 619 88 3 7 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1983 pair_query0619
    holo_map088 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 9 61 48 13 3 13 17 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query2890 ordered_query4135 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    61 9 48 85 2 23 2 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2942 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0646 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 9 61 43 85 2 11 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3225
    ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0334 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 61 9 43 13 3 14 5 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3277 ordered_query0646 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1983_0784 :
    rowColumnCheck integerGrams directData pair1983 784 = true :=
  row_decoded_column integerGrams directData pair1983 pair0784 784 pair_query0784.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1983 pair0784 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1983 pair0784 43 48 12 58 0 0 0 0 0 pair_query1983.permutations pair_query0784.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1983 pair0784 1983 784 88 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1983 pair_query0784 holo_map088 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    12 58 48 1 1 16 31 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2893 ordered_query3934 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0671 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 58 12 48 89 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2939 ordered_query0852 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 12 58 43 89 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3228 ordered_query3929 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 58 12 43 1 1 21 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3274 ordered_query0847
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0846 (by decide +kernel) )) scalar065_10)

theorem coefficient_1983_0837 :
    rowColumnCheck integerGrams directData pair1983 837 = true :=
  row_decoded_column integerGrams directData pair1983 pair0837 837 pair_query0837.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1983 pair0837 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1983 pair0837 43 48 13 57 0 0 0 0 0 pair_query1983.permutations pair_query0837.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1983 pair0837 1983 837 88 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1983 pair_query0837 holo_map088 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    13 57 48 9 2 13 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2894 ordered_query3867 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 57 13 48 81 2 21 2 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2938 ordered_query0919 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0590 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 13 57 43 81 2 11 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3229 ordered_query3862 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0332 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 57 13 43 9 2 21 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3273 ordered_query0914 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_1983_0893 :
    rowColumnCheck integerGrams directData pair1983 893 = true :=
  row_decoded_column integerGrams directData pair1983 pair0893 893 pair_query0893.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1983 pair0893 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1983
    pair0893 43 48 14 60 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1983.permutations pair_query0893.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1983 pair0893 1983 893 88 3 7 3 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1983 pair_query0893 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 14 60 48 137 2 13 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2895 ordered_query4068 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 60 14 48 209 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2941 ordered_query0986 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 14 60 43 209 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3230 ordered_query4063
    mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 60 14 43 137 2 22 4 28 (-1) 1 (-2556943669287072203584182165)
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3276 ordered_query0981 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620 (by decide +kernel) )) scalar056_06)

theorem coefficient_1983_0944 :
    rowColumnCheck integerGrams directData pair1983 944 = true :=
  row_decoded_column integerGrams directData pair1983 pair0944 944 pair_query0944.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1983 pair0944 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1983 pair0944 43 48 15 59 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1983.permutations
    pair_query0944.permutations (row_hnum_of_cached_queries integerGrams directData pair1983 pair0944 1983 944 88 3 7 4 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1983
    pair_query0944 holo_map088 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 15 59 48 129 2 13 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2896 ordered_query4001 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    59 15 48 217 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2940 ordered_query1053 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 15 59 43 217 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3231 ordered_query3996 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48
    59 15 43 129 2 23 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3275 ordered_query1048 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0648 (by decide +kernel) )) scalar056_02)

theorem coefficient_1983_1858 :
    rowColumnCheck integerGrams directData pair1983 1858 = true :=
  row_decoded_column integerGrams directData pair1983 pair1858 1858 pair_query1858.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1983 pair1858 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1983
    pair1858 43 48 38 53 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1983.permutations pair_query1858.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1983 pair1858 1983 1858 88 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1983 pair_query1858
    holo_map088 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 38 53 48 72 2 14 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2919 ordered_query3599 mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0407 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    53 38 48 16 1 36 31 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2934 ordered_query2594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1471 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 38 53 43 16 1 21 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query3254 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0866 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 48 53 38 43 72 2 6 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3269 ordered_query2589 mixed_map072 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0173 (by decide +kernel) )) scalar056_07)

theorem coefficient_1983_1983 :
    rowColumnCheck integerGrams directData pair1983 1983 = true :=
  row_decoded_column integerGrams directData pair1983 pair1983 1983 pair_query1983.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1983 pair1983 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1983
    pair1983 43 48 43 48 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1983.permutations pair_query1983.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1983 pair1983 1983 1983 88 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1983 pair_query1983 holo_map088
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 48 48 0 0 43 48 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2924 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2929 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 48
    43 48 88 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2929 ordered_query2929 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 43 48 43 88 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3259
    ordered_query3259 mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 43 43 0 0 48 43 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3264 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3259 (by decide +kernel) )) scalar056_13)

theorem coefficient_1984_0194 :
    rowColumnCheck integerGrams directData pair1984 194 = true :=
  row_decoded_column integerGrams directData pair1984 pair0194 194 pair_query0194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1984 pair0194 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1984 pair0194 43 49 2 63 0 0 0 0 0 pair_query1984.permutations pair_query0194.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1984 pair0194 1984 194 216 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1984 pair_query0194 holo_map216 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    2 63 49 201 3 11 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2883 ordered_query4270 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 63 2 49 17 1 26 2 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2944 ordered_query0183 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 2 63 43 17 1 12 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3285 ordered_query4264
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0516 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 63 2 43 201 3 14 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3346 ordered_query0177 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) )) scalar065_10)

theorem coefficient_1984_0443 :
    rowColumnCheck integerGrams directData pair1984 443 = true :=
  row_decoded_column integerGrams directData pair1984 pair0443 443 pair_query0443.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1984 pair0443 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1984 pair0443 43 49 6 62 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1984.permutations
    pair_query0443.permutations (row_hnum_of_cached_queries integerGrams directData pair1984 pair0443 1984 443 216 3 7 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1984
    pair_query0443 holo_map216 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 6 62 49 205 3 13 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2887 ordered_query4203 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    62 6 49 21 2 23 3 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2943 ordered_query0451 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 6 62 43 21 2 12 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3289
    ordered_query4197 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 62 6 43 205 3 14 5 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3345 ordered_query0445 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1984_0676 :
    rowColumnCheck integerGrams directData pair1984 676 = true :=
  row_decoded_column integerGrams directData pair1984 pair0676 676 pair_query0676.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1984 pair0676 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1984
    pair0676 43 49 10 61 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1984.permutations pair_query0676.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1984 pair0676 1984 676 216 3 7 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1984 pair_query0676
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 10 61 49 141 3 13 17 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query2891 ordered_query4136 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    61 10 49 85 2 23 3 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2942 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0647 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 61 43 85 2 12 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3293
    ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0362 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 61 10 43 141 3 14 5 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3344 ordered_query0713 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1984_0785 :
    rowColumnCheck integerGrams directData pair1984 785 = true :=
  row_decoded_column integerGrams directData pair1984 pair0785 785 pair_query0785.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1984 pair0785 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1984 pair0785 43 49 12 59 0 0 0 0 0 pair_query1984.permutations pair_query0785.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1984 pair0785 1984 785 216 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1984 pair_query0785 holo_map216 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    12 59 49 1 1 16 32 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2893 ordered_query4002 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0672 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 59 12 49 217 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2940 ordered_query0853 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 12 59 43 217 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3295 ordered_query3996 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 59 12 43 1 1 22 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3342 ordered_query0847
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0886 (by decide +kernel) )) scalar065_10)

theorem coefficient_1984_0840 :
    rowColumnCheck integerGrams directData pair1984 840 = true :=
  row_decoded_column integerGrams directData pair1984 pair0840 840 pair_query0840.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1984 pair0840 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1984 pair0840 43 49 13 60 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1984.permutations
    pair_query0840.permutations (row_hnum_of_cached_queries integerGrams directData pair1984 pair0840 1984 840 216 3 7 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1984
    pair_query0840 holo_map216 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 13 60 49 9 2 13 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2894 ordered_query4069 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    60 13 49 209 3 15 4 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2941 ordered_query0920 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 13 60 43 209 3 9 16 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3296 ordered_query4063 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49
    60 13 43 9 2 22 4 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3343 ordered_query0914 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0620 (by decide +kernel) )) scalar056_02)

theorem coefficient_1984_0890 :
    rowColumnCheck integerGrams directData pair1984 890 = true :=
  row_decoded_column integerGrams directData pair1984 pair0890 890 pair_query0890.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1984 pair0890 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1984 pair0890 43 49 14 57 0 0 0 0 0 pair_query1984.permutations pair_query0890.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1984 pair0890 1984 890 216 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1984 pair_query0890 holo_map216 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    14 57 49 137 2 13 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2895 ordered_query3868 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 57 14 49 81 2 21 3 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2938 ordered_query0987 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0591 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 14 57 43 81 2 12 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3297 ordered_query3862 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0360 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 57 14 43 137 2 21 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3340 ordered_query0981 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_1984_0943 :
    rowColumnCheck integerGrams directData pair1984 943 = true :=
  row_decoded_column integerGrams directData pair1984 pair0943 943 pair_query0943.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1984 pair0943 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1984
    pair0943 43 49 15 58 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1984.permutations pair_query0943.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1984 pair0943 1984 943 216 3 7 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1984 pair_query0943
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 15 58 49 129 2 13 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query2896 ordered_query3935 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0391 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    58 15 49 89 3 15 4 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2939 ordered_query1054 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0274 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 15 58 43 89 3 9 16 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3298
    ordered_query3929 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0178 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 58 15 43 129 2 22 4 28 (-1) 1
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3341 ordered_query1048 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0620
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1984_1886 :
    rowColumnCheck integerGrams directData pair1984 1886 = true :=
  row_decoded_column integerGrams directData pair1984 pair1886 1886 pair_query1886.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1984 pair1886 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1984
    pair1886 43 49 39 53 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1984.permutations pair_query1886.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1984 pair1886 1984 1886 216 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1984 pair_query1886
    holo_map216 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 39 53 49 200 2 14 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2920 ordered_query3600 mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0407 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    53 39 49 16 1 36 32 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2934 ordered_query2662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1472 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 39 53 43 16 1 22 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query3322 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0906 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 49 53 39 43 200 2 6 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3336 ordered_query2656 mixed_map200 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0173 (by decide +kernel) )) scalar056_07)

theorem coefficient_1984_1984 :
    rowColumnCheck integerGrams directData pair1984 1984 = true :=
  row_decoded_column integerGrams directData pair1984 pair1984 1984 pair_query1984.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1984 pair1984 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1984
    pair1984 43 49 43 49 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1984.permutations pair_query1984.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1984 pair1984 1984 1984 216 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1984 pair_query1984 holo_map216
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 49 49 0 0 43 49 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2924 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2930 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 49
    43 49 216 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2930 ordered_query2930 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 43 49 43 216 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3326
    ordered_query3326 mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 43 43 0 0 49 43 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3332 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3326 (by decide +kernel) )) scalar056_13)

theorem coefficient_1985_0258 :
    rowColumnCheck integerGrams directData pair1985 258 = true :=
  row_decoded_column integerGrams directData pair1985 pair0258 258 pair_query0258.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair0258 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1985 pair0258 43 50 3 63 0 0 0 0 0 pair_query1985.permutations pair_query0258.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1985 pair0258 1985 258 208 3 7 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1985 pair_query0258 holo_map208 holo_dim3 holo_nums3 entry_holo3_0063 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    3 63 50 193 3 11 17 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2884 ordered_query4271 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0215 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 63 3 50 17 1 26 3 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2944 ordered_query0251 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1043 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 3 63 43 17 1 13 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3353 ordered_query4264
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 63 3 43 193 3 14 0 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3413 ordered_query0244 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0252 (by decide +kernel) )) scalar065_10)

theorem coefficient_1985_0503 :
    rowColumnCheck integerGrams directData pair1985 503 = true :=
  row_decoded_column integerGrams directData pair1985 pair0503 503 pair_query0503.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair0503 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1985 pair0503 43 50 7 62 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1985.permutations
    pair_query0503.permutations (row_hnum_of_cached_queries integerGrams directData pair1985 pair0503 1985 503 208 3 7 6 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1985
    pair_query0503 holo_map208 holo_dim3 holo_nums3 entry_holo3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 7 62 50 197 3 13 17 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2888 ordered_query4204 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    62 7 50 21 2 23 4 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2943 ordered_query0519 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 7 62 43 21 2 13 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3357
    ordered_query4197 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 62 7 43 197 3 14 5 18 1 (-1)
    23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3412 ordered_query0512 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_01)

theorem coefficient_1985_0732 :
    rowColumnCheck integerGrams directData pair1985 732 = true :=
  row_decoded_column integerGrams directData pair1985 pair0732 732 pair_query0732.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair0732 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1985
    pair0732 43 50 11 61 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1985.permutations pair_query0732.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1985 pair0732 1985 732 208 3 7 5 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1985 pair_query0732
    holo_map208 holo_dim3 holo_nums3 entry_holo3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 11 61 50 133 3 13 17 18 1 1 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query2892 ordered_query4137 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0251 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    61 11 50 85 2 23 4 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2942 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0648 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 61 43 85 2 13 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3361
    ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 61 11 43 133 3 14 5 18 1 1
    23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3411 ordered_query0780 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0257
    (by decide +kernel) )) scalar056_05)

theorem coefficient_1985_0786 :
    rowColumnCheck integerGrams directData pair1985 786 = true :=
  row_decoded_column integerGrams directData pair1985 pair0786 786 pair_query0786.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair0786 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1985 pair0786 43 50 12 60 0 0 0 0 0 pair_query1985.permutations pair_query0786.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1985 pair0786 1985 786 208 3 7 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1985 pair_query0786 holo_map208 holo_dim3 holo_nums3 entry_holo3_0064 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    12 60 50 1 1 16 33 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2893 ordered_query4070 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0673 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 60 12 50 209 3 15 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2941 ordered_query0854 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0271 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 12 60 43 209 3 8 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3362 ordered_query4063 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 60 12 43 1 1 23 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3410 ordered_query0847
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0926 (by decide +kernel) )) scalar065_10)

theorem coefficient_1985_0839 :
    rowColumnCheck integerGrams directData pair1985 839 = true :=
  row_decoded_column integerGrams directData pair1985 pair0839 839 pair_query0839.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair0839 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1985
    pair0839 43 50 13 59 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1985.permutations pair_query0839.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1985 pair0839 1985 839 208 3 7 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1985 pair_query0839
    holo_map208 holo_dim3 holo_nums3 entry_holo3_0067 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 13 59 50 9 2 13 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query2894 ordered_query4003 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 59 13 50 217 3 15 3 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2940 ordered_query0921 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0273
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 13 59 43 217 3 10 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3363 ordered_query3996
    mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 59 13 43 9 2 23 4 28 1 1 2556943669287072203584182165
    2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3409 ordered_query0914 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0648 (by decide +kernel) )) scalar056_06)

theorem coefficient_1985_0891 :
    rowColumnCheck integerGrams directData pair1985 891 = true :=
  row_decoded_column integerGrams directData pair1985 pair0891 891 pair_query0891.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair0891 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1985 pair0891 43 50 14 58 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1985.permutations
    pair_query0891.permutations (row_hnum_of_cached_queries integerGrams directData pair1985 pair0891 1985 891 208 3 7 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1985
    pair_query0891 holo_map208 holo_dim3 holo_nums3 entry_holo3_0066 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 14 58 50 137 2 13 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query2895 ordered_query3936 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0390 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    58 14 50 89 3 15 3 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query2939 ordered_query0988 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0273 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 14 58 43 89 3 10 16 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3364
    ordered_query3929 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0196 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 58 14 43 137 2 23 4 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3408 ordered_query0981 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0648
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1985_0942 :
    rowColumnCheck integerGrams directData pair1985 942 = true :=
  row_decoded_column integerGrams directData pair1985 pair0942 942 pair_query0942.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair0942 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1985 pair0942 43 50 15 57 0 0 0 0 0 pair_query1985.permutations pair_query0942.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1985 pair0942 1985 942 208 3 7 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1985 pair_query0942 holo_map208 holo_dim3 holo_nums3 entry_holo3_0065 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    15 57 50 129 2 13 24 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2896 ordered_query3869 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 57 15 50 81 2 21 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2938 ordered_query1055 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0592 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 15 57 43 81 2 13 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3365 ordered_query3862 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0388 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 57 15 43 129 2 21 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3407 ordered_query1048 mixed_map129
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0592 (by decide +kernel) )) scalar065_10)

theorem coefficient_1985_1913 :
    rowColumnCheck integerGrams directData pair1985 1913 = true :=
  row_decoded_column integerGrams directData pair1985 pair1913 1913 pair_query1913.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair1913 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1985
    pair1913 43 50 40 53 (-147178812726996483213160830450) 9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400 pair_query1985.permutations pair_query1913.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1985 pair1913 1985 1913 208 3 7 8 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1985 pair_query1913
    holo_map208 holo_dim3 holo_nums3 entry_holo3_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 53 50 192 2 14 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query2921 ordered_query3601 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0407 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    53 40 50 16 1 36 33 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2934 ordered_query2730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1473 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 40 53 43 16 1 23 26 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query3390 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0946 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 50 53 40 43 192 2 6 5 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query3403 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0173 (by decide +kernel) )) scalar056_07)

theorem coefficient_1985_1985 :
    rowColumnCheck integerGrams directData pair1985 1985 = true :=
  row_decoded_column integerGrams directData pair1985 pair1985 1985 pair_query1985.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1985 pair1985 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1985
    pair1985 43 50 43 50 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1985.permutations pair_query1985.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1985 pair1985 1985 1985 208 3 7 7 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1985 pair_query1985 holo_map208
    holo_dim3 holo_nums3 entry_holo3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 50 50 0 0 43 50 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query2924 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2931 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 50
    43 50 208 3 17 17 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2931 ordered_query2931 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 43 50 43 208 3 14 14 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3393
    ordered_query3393 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0266 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 43 43 0 0 50 43 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3400 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3393 (by decide +kernel) )) scalar056_13)

theorem coefficient_1986_0062 :
    rowColumnCheck integerGrams directData pair1986 62 = true :=
  row_decoded_column integerGrams directData pair1986 pair0062 62 pair_query0062.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0062 23865452385123749400000000000 0 (-4) (43959003320686355992444273920 +
    (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1986
    pair0062 43 51 0 62 43959003320686355992444273920 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 pair_query1986.permutations pair_query0062.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1986 pair0062 1986 62 84 2 12 0 14 1 1 43959003320686355992444273920 43959003320686355992444273920 _ _ IntegerQuarticData.holo2 pair_query1986 pair_query0062 holo_map084 holo_dim2
    holo_nums2 entry_holo2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 0 62 51 65 2 17 26 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
    ordered_query2881 ordered_query4205 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 62 0 51 21 2 23 0 28 (-1)
    1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query2943 ordered_query0051 mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0644
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 0 62 43 21 2 17 26 28 1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query3417 ordered_query4197
    mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0502 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 62 0 43 65 2 23 0 28 (-1) 1 (-12875701554952160401888931520)
    12875701554952160401888931520 IntegerQuarticData.mixed2 ordered_query3479 ordered_query0043 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0644 (by decide +kernel) )) scalar056_04)

theorem coefficient_1986_0321 :
    rowColumnCheck integerGrams directData pair1986 321 = true :=
  row_decoded_column integerGrams directData pair1986 pair0321 321 pair_query0321.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0321 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1986 pair0321 43 51 4 63 0 0 0 0 0 pair_query1986.permutations pair_query0321.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1986 pair0321 1986 321 84 2 12 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1986 pair_query0321 holo_map084 holo_dim2 holo_nums2 entry_holo2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    4 63 51 69 2 19 27 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2885 ordered_query4272 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0559 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 63 4 51 17 1 26 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2944 ordered_query0319 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1044 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 4 63 43 17 1 14 36 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3421 ordered_query4264
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0596 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 63 4 43 69 2 22 8 28 (-1) (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3480 ordered_query0311 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0624 (by decide +kernel) )) scalar065_10)

theorem coefficient_1986_0557 :
    rowColumnCheck integerGrams directData pair1986 557 = true :=
  row_decoded_column integerGrams directData pair1986 pair0557 557 pair_query0557.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0557 23865452385123749400000000000 0 4 (48757056057902854962638029692 +
    ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1986 pair0557 43 51 8 57 48757056057902854962638029692 (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) pair_query1986.permutations
    pair_query0557.permutations (row_hnum_of_cached_queries integerGrams directData pair1986 pair0557 1986 557 84 2 12 1 14 1 1 48757056057902854962638029692 48757056057902854962638029692 _ _ IntegerQuarticData.holo2 pair_query1986
    pair_query0557 holo_map084 holo_dim2 holo_nums2 entry_holo2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 8 57 51 5 2 19 24 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query2889 ordered_query3870 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    57 8 51 81 2 21 8 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query2938 ordered_query0587 mixed_map081 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0596 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 8 57 43 81 2 19 24 28 (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423)
    IntegerQuarticData.mixed2 ordered_query3425 ordered_query3862 mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0556 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    57 8 43 5 2 21 8 28 1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2 ordered_query3474 ordered_query0579 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0596 (by decide +kernel) )) scalar056_12)

theorem coefficient_1986_0616 :
    rowColumnCheck integerGrams directData pair1986 616 = true :=
  row_decoded_column integerGrams directData pair1986 pair0616 616 pair_query0616.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0616 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1986 pair0616 43 51 9 58 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1986.permutations
    pair_query0616.permutations (row_hnum_of_cached_queries integerGrams directData pair1986 pair0616 1986 616 84 2 12 2 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1986
    pair_query0616 holo_map084 holo_dim2 holo_nums2 entry_holo2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 9 58 51 13 3 13 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2890 ordered_query3937 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    58 9 51 89 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2939 ordered_query0654 mixed_map089 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 9 58 43 89 3 13 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3426 ordered_query3929 mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    58 9 43 13 3 15 5 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3475 ordered_query0646 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0275 (by decide +kernel) )) scalar063_02)

theorem coefficient_1986_0674 :
    rowColumnCheck integerGrams directData pair1986 674 = true :=
  row_decoded_column integerGrams directData pair1986 pair0674 674 pair_query0674.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0674 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1986 pair0674 43 51 10 59 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1986.permutations
    pair_query0674.permutations (row_hnum_of_cached_queries integerGrams directData pair1986 pair0674 1986 674 84 2 12 3 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1986
    pair_query0674 holo_map084 holo_dim2 holo_nums2 entry_holo2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 10 59 51 141 3 13 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2891 ordered_query4004 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    59 10 51 217 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2940 ordered_query0721 mixed_map217 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 10 59 43 217 3 13 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3427 ordered_query3996 mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    59 10 43 141 3 15 5 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3476 ordered_query0713 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0275 (by decide +kernel) )) scalar063_02)

theorem coefficient_1986_0731 :
    rowColumnCheck integerGrams directData pair1986 731 = true :=
  row_decoded_column integerGrams directData pair1986 pair0731 731 pair_query0731.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0731 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1986 pair0731 43 51 11 60 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1986.permutations
    pair_query0731.permutations (row_hnum_of_cached_queries integerGrams directData pair1986 pair0731 1986 731 84 2 12 4 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1986
    pair_query0731 holo_map084 holo_dim2 holo_nums2 entry_holo2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 11 60 51 133 3 13 16 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2892 ordered_query4071 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    60 11 51 209 3 15 5 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2941 ordered_query0788 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0275 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 11 60 43 209 3 13 16 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3428 ordered_query4063 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0250 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    60 11 43 133 3 15 5 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3477 ordered_query0780 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0275 (by decide +kernel) )) scalar063_02)

theorem coefficient_1986_0787 :
    rowColumnCheck integerGrams directData pair1986 787 = true :=
  row_decoded_column integerGrams directData pair1986 pair0787 787 pair_query0787.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair0787 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1986 pair0787 43 51 12 61 0 0 0 0 0 pair_query1986.permutations pair_query0787.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1986 pair0787 1986 787 84 2 12 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1986 pair_query0787 holo_map084 holo_dim2 holo_nums2 entry_holo2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    12 61 51 1 1 16 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2893 ordered_query4138 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0674 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 61 12 51 85 2 23 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2942 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0653 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 61 43 85 2 18 26 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0530 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 61 12 43 1 1 24 6 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3478 ordered_query0847
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0966 (by decide +kernel) )) scalar065_10)

theorem coefficient_1986_1240 :
    rowColumnCheck integerGrams directData pair1986 1240 = true :=
  row_decoded_column integerGrams directData pair1986 pair1240 1240 pair_query1240.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair1240 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1986 pair1240 43 51 21 64 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1986.permutations
    pair_query1240.permutations (row_hnum_of_cached_queries integerGrams directData pair1986 pair1240 1986 1240 84 2 12 5 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1986
    pair_query1240 holo_map084 holo_dim2 holo_nums2 entry_holo2_0173 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 21 64 51 7 3 10 17 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2902 ordered_query4339 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    64 21 51 83 3 14 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2945 ordered_query1458 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 21 64 43 83 3 10 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3438 ordered_query4331 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    64 21 43 7 3 14 3 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3481 ordered_query1450 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0255 (by decide +kernel) )) scalar063_02)

theorem coefficient_1986_1535 :
    rowColumnCheck integerGrams directData pair1986 1535 = true :=
  row_decoded_column integerGrams directData pair1986 pair1535 1535 pair_query1535.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair1535 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1986 pair1535 43 51 28 65 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1986.permutations
    pair_query1535.permutations (row_hnum_of_cached_queries integerGrams directData pair1986 pair1535 1986 1535 84 2 12 6 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1986
    pair_query1535 holo_map084 holo_dim2 holo_nums2 entry_holo2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 28 65 51 39 3 10 17 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2909 ordered_query4406 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    65 28 51 115 3 14 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2946 ordered_query1927 mixed_map115 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 28 65 43 115 3 10 17 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3445 ordered_query4398 mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51
    65 28 43 39 3 14 3 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3482 ordered_query1919 mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0255 (by decide +kernel) )) scalar063_02)

theorem coefficient_1986_1781 :
    rowColumnCheck integerGrams directData pair1986 1781 = true :=
  row_decoded_column integerGrams directData pair1986 pair1781 1781 pair_query1781.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair1781 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1986 pair1781 43 51 35 66 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1986.permutations
    pair_query1781.permutations (row_hnum_of_cached_queries integerGrams directData pair1986 pair1781 1986 1781 84 2 12 7 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1986
    pair_query1781 holo_map084 holo_dim2 holo_nums2 entry_holo2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 35 66 51 37 3 10 17 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2916 ordered_query4473 First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 43 66 35 51 113 3 14 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2947 ordered_query2396 First066Data.first066_mixed_map113
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0255 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 35 66 43 113 3 10 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3452 ordered_query4465 First066Data.first066_mixed_map113 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0197 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 51 66 35 43 37 3 14 3 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3483 ordered_query2388
    First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0255 (by decide +kernel) )) scalar063_02)

theorem coefficient_1986_1828 :
    rowColumnCheck integerGrams directData pair1986 1828 = true :=
  row_decoded_column integerGrams directData pair1986 pair1828 1828 pair_query1828.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair1828 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1986 pair1828 43 51 37 52 0 0 0 0 0 pair_query1986.permutations pair_query1828.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1986 pair1828 1986 1828 84 2 12 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1986 pair_query1828 holo_map084 holo_dim2 holo_nums2 entry_holo2_0179 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    43 37 52 51 64 1 17 28 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2918 ordered_query3535 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0708 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 52 37 51 20 2 27 24 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2933 ordered_query2530 First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0780 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 37 52 43 20 2 21 22 28 (-1) (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3454 ordered_query3527
    First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0610 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 52 37 43 64 1 38 7 40 (-1) 1 0 0
    IntegerQuarticData.mixed1 ordered_query3469 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1527 (by decide +kernel) )) scalar065_10)

theorem coefficient_1986_1939 :
    rowColumnCheck integerGrams directData pair1986 1939 = true :=
  row_decoded_column integerGrams directData pair1986 pair1939 1939 pair_query1939.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1986 pair1939 23865452385123749400000000000 0 4 ((-85124018780224950679424991720) +
    ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1986 pair1939 43 51 41 53 (-85124018780224950679424991720) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) pair_query1986.permutations
    pair_query1939.permutations (row_hnum_of_cached_queries integerGrams directData pair1986 pair1939 1986 1939 84 2 12 13 14 1 1 (-85124018780224950679424991720) (-85124018780224950679424991720) _ _ IntegerQuarticData.holo2 pair_query1986
    pair_query1939 holo_map084 holo_dim2 holo_nums2 entry_holo2_0181 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 41 53 51 68 1 37 38 40 (-1) (-1) (-2584447690067511730143752070)
    (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2922 ordered_query3602 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 53 41 51 16 1 36 34 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query2934 ordered_query2798
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1474 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 41 53 43 16 1 24 26 40 (-1) (-1)
    (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3458 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
    entry_mixed1_0986 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 53 41 43 68 1 28 27 40 (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1 ordered_query3470
    ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1147 (by decide +kernel) )) scalar056_11)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
