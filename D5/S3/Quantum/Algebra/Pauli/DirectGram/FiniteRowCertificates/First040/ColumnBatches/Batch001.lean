/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040/ColumnBatches/Batch001.coefficient_1902_1685
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.CachedPart09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.CachedPart02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1902_1685 :
    rowColumnCheck integerGrams directData pair1902 1685 = true :=
  row_decoded_column integerGrams directData pair1902 pair1685 1685 pair_query1685.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1902 pair1685 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1902 pair1685 40 42 33 35 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1902.permutations
    pair_query1685.permutations (row_hnum_of_cached_queries integerGrams directData pair1902 pair1685 1902 1685 196 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1902
    pair_query1685 holo_map196 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 33 35 42 33 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2713 ordered_query2387 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 35 33 42 229 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2715 ordered_query2253 mixed_map229 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 33 35 40 229 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2847 ordered_query2385 mixed_map229 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42
    35 33 40 33 2 15 4 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2849 ordered_query2251 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0424 (by decide +kernel) )) scalar063_05)

theorem coefficient_1902_1902 :
    rowColumnCheck integerGrams directData pair1902 1902 = true :=
  row_decoded_column integerGrams directData pair1902 pair1902 1902 pair_query1902.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1902 pair1902 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1902
    pair1902 40 42 40 42 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1902.permutations pair_query1902.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1902 pair1902 1902 1902 196 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1902 pair_query1902 holo_map196
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 42 42 0 0 40 42 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2720 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2722 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 42
    40 42 196 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2722 ordered_query2722 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 40 42 40 196 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2854
    ordered_query2854 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 42 40 40 0 0 42 40 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2856 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2854 (by decide +kernel) )) scalar063_06)

theorem coefficient_1902_2127 :
    rowColumnCheck integerGrams directData pair1902 2127 = true :=
  row_decoded_column integerGrams directData pair1902 pair2127 2127 pair_query2127.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1902 pair2127 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1902 pair2127 40 42 50 52 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1902.permutations
    pair_query2127.permutations (row_hnum_of_cached_queries integerGrams directData pair1902 pair2127 1902 2127 196 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1902
    pair_query2127 holo_map196 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 50 52 42 16 1 33 25 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2730 ordered_query3526 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1345 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 52 50 42 212 3 16 14 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2732 ordered_query3392 mixed_map212
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 50 52 40 212 3 17 15 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2864 ordered_query3524 mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0321 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 42 52 50 40 16 1 35 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2866 ordered_query3390
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1423 (by decide +kernel) )) scalar063_00)

theorem coefficient_1902_2252 :
    rowColumnCheck integerGrams directData pair1902 2252 = true :=
  row_decoded_column integerGrams directData pair1902 pair2252 2252 pair_query2252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1902 pair2252 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1902 pair2252 40 42 60 62 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1902.permutations
    pair_query2252.permutations (row_hnum_of_cached_queries integerGrams directData pair1902 pair2252 1902 2252 196 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1902
    pair_query2252 holo_map196 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60 62 42 17 1 23 35 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2740 ordered_query4196 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0955 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 62 60 42 213 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2742 ordered_query4062 mixed_map213
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 60 62 40 213 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2874 ordered_query4194 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 42 62 60 40 17 1 25 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2876 ordered_query4060
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1033 (by decide +kernel) )) scalar063_00)

theorem coefficient_1903_0015 :
    rowColumnCheck integerGrams directData pair1903 15 = true :=
  row_decoded_column integerGrams directData pair1903 pair0015 15 pair_query0015.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair0015 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1903 pair0015 40 43 0 15 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1903.permutations
    pair_query0015.permutations (row_hnum_of_cached_queries integerGrams directData pair1903 pair0015 1903 15 192 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1903
    pair_query0015 holo_map192 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 0 15 43 129 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2680 ordered_query1048 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    15 0 43 65 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2695 ordered_query0043 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 0 15 40 65 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2 ordered_query2881
    ordered_query1045 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 15 0 40 129 2 13 0 28 1 1
    (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2896 ordered_query0040 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0364
    (by decide +kernel) )) scalar063_04)

theorem coefficient_1903_0080 :
    rowColumnCheck integerGrams directData pair1903 80 = true :=
  row_decoded_column integerGrams directData pair1903 pair0080 80 pair_query0080.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair0080 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1903 pair0080 40 43 1 14 0 0 0 0 0 pair_query1903.permutations pair_query0080.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1903 pair0080 1903 80 192 2 5 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1903 pair_query0080 holo_map192 holo_dim2 holo_nums2 entry_holo2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    1 14 43 137 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2681 ordered_query0981 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 14 1 43 73 3 10 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2694 ordered_query0110 mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 1 14 40 73 3 11 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2882 ordered_query0978 mixed_map073 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 14 1 40 137 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2895 ordered_query0107 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )) scalar065_10)

theorem coefficient_1903_0144 :
    rowColumnCheck integerGrams directData pair1903 144 = true :=
  row_decoded_column integerGrams directData pair1903 pair0144 144 pair_query0144.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair0144 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1903 pair0144 40 43 2 13 0 0 0 0 0 pair_query1903.permutations pair_query0144.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1903 pair0144 1903 144 192 2 5 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1903 pair_query0144 holo_map192 holo_dim2 holo_nums2 entry_holo2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    2 13 43 9 2 19 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2682 ordered_query0914 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 13 2 43 201 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2693 ordered_query0177 mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 2 13 40 201 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2883 ordered_query0911 mixed_map201 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 13 2 40 9 2 13 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2894 ordered_query0174 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )) scalar065_10)

theorem coefficient_1903_0207 :
    rowColumnCheck integerGrams directData pair1903 207 = true :=
  row_decoded_column integerGrams directData pair1903 pair0207 207 pair_query0207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair0207 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1903 pair0207 40 43 3 12 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1903.permutations
    pair_query0207.permutations (row_hnum_of_cached_queries integerGrams directData pair1903 pair0207 1903 207 192 2 5 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1903
    pair_query0207 holo_map192 holo_dim2 holo_nums2 entry_holo2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 3 12 43 1 1 13 6 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2683 ordered_query0847 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0526 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 12 3 43 193 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2692 ordered_query0244 mixed_map193 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 3 12 40 193 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2884 ordered_query0844 mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    12 3 40 1 1 16 3 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2893 ordered_query0241 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0643 (by decide +kernel) )) scalar063_03)

theorem coefficient_1903_0269 :
    rowColumnCheck integerGrams directData pair1903 269 = true :=
  row_decoded_column integerGrams directData pair1903 pair0269 269 pair_query0269.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair0269 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1903 pair0269 40 43 4 11 0 0 0 0 0 pair_query1903.permutations pair_query0269.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1903 pair0269 1903 269 192 2 5 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1903 pair_query0269 holo_map192 holo_dim2 holo_nums2 entry_holo2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 4 11 43 133 3 8 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2684 ordered_query0780 mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 11 4 43 69 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2691 ordered_query0311 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 4 11 40 69 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2885 ordered_query0777 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 11 4 40 133 3 13 1 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2892 ordered_query0308 mixed_map133
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_1903_0330 :
    rowColumnCheck integerGrams directData pair1903 330 = true :=
  row_decoded_column integerGrams directData pair1903 pair0330 330 pair_query0330.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair0330 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1903 pair0330 40 43 5 10 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1903.permutations
    pair_query0330.permutations (row_hnum_of_cached_queries integerGrams directData pair1903 pair0330 1903 330 192 2 5 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1903
    pair_query0330 holo_map192 holo_dim2 holo_nums2 entry_holo2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 5 10 43 141 3 10 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2685 ordered_query0713 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    10 5 43 77 3 10 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2690 ordered_query0378 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 5 10 40 77 3 13 3 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2886
    ordered_query0710 mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 10 5 40 141 3 13 3 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2891 ordered_query0375 mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1903_0390 :
    rowColumnCheck integerGrams directData pair1903 390 = true :=
  row_decoded_column integerGrams directData pair1903 pair0390 390 pair_query0390.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair0390 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1903
    pair0390 40 43 6 9 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1903.permutations pair_query0390.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1903 pair0390 1903 390 192 2 5 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1903 pair_query0390 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 6 9 43 13 3 10 5 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2686 ordered_query0646 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 9 6 43 205 3 10 5 18 (-1)
    (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2689 ordered_query0445 mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 6 9 40 205 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2887 ordered_query0643
    mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 9 6 40 13 3 13 3 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2890 ordered_query0442 mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) )) scalar063_01)

theorem coefficient_1903_0449 :
    rowColumnCheck integerGrams directData pair1903 449 = true :=
  row_decoded_column integerGrams directData pair1903 pair0449 449 pair_query0449.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair0449 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1903 pair0449 40 43 7 8 0 0 0 0 0 pair_query1903.permutations pair_query0449.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1903 pair0449 1903 449 192 2 5 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1903 pair_query0449 holo_map192 holo_dim2 holo_nums2 entry_holo2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 7 8 43 5 2 13 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2687 ordered_query0579 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 8 7 43 197 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2688 ordered_query0512 mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 7 8 40 197 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2888 ordered_query0576 mixed_map197 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 8 7 40 5 2 19 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2889 ordered_query0509 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )) scalar065_10)

theorem coefficient_1903_1105 :
    rowColumnCheck integerGrams directData pair1903 1105 = true :=
  row_decoded_column integerGrams directData pair1903 pair1105 1105 pair_query1105.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair1105 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1903 pair1105 40 43 19 22 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1903.permutations
    pair_query1105.permutations (row_hnum_of_cached_queries integerGrams directData pair1903 pair1105 1903 1105 192 2 5 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1903
    pair_query1105 holo_map192 holo_dim2 holo_nums2 entry_holo2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 19 22 43 3 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2699 ordered_query1517 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 22 19 43 195 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2702 ordered_query1316 mixed_map195 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 19 22 40 195 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2900 ordered_query1514 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    22 19 40 3 2 16 4 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2903 ordered_query1313 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0452 (by decide +kernel) )) scalar063_05)

theorem coefficient_1903_1420 :
    rowColumnCheck integerGrams directData pair1903 1420 = true :=
  row_decoded_column integerGrams directData pair1903 pair1420 1420 pair_query1420.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair1420 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1903 pair1420 40 43 26 29 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1903.permutations
    pair_query1420.permutations (row_hnum_of_cached_queries integerGrams directData pair1903 pair1420 1903 1420 192 2 5 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1903
    pair_query1420 holo_map192 holo_dim2 holo_nums2 entry_holo2_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 26 29 43 35 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2706 ordered_query1986 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 29 26 43 227 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2709 ordered_query1785 mixed_map227 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 26 29 40 227 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2907 ordered_query1983 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    29 26 40 35 2 16 4 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2910 ordered_query1782 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0452 (by decide +kernel) )) scalar063_05)

theorem coefficient_1903_1686 :
    rowColumnCheck integerGrams directData pair1903 1686 = true :=
  row_decoded_column integerGrams directData pair1903 pair1686 1686 pair_query1686.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair1686 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1903 pair1686 40 43 33 36 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1903.permutations
    pair_query1686.permutations (row_hnum_of_cached_queries integerGrams directData pair1903 pair1686 1903 1686 192 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1903
    pair_query1686 holo_map192 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 33 36 43 33 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2713 ordered_query2455 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 36 33 43 225 4 3 1 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2716 ordered_query2254 mixed_map225 First066Data.first066_mixed_dim4
    First066Data.first066_mixed_nums4 entry_mixed4_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 33 36 40 225 4 4 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280)
    IntegerQuarticData.mixed4 ordered_query2914 ordered_query2452 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43
    36 33 40 33 2 16 4 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2917 ordered_query2251 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0452 (by decide +kernel) )) scalar063_05)

theorem coefficient_1903_1903 :
    rowColumnCheck integerGrams directData pair1903 1903 = true :=
  row_decoded_column integerGrams directData pair1903 pair1903 1903 pair_query1903.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair1903 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1903
    pair1903 40 43 40 43 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1903.permutations pair_query1903.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1903 pair1903 1903 1903 192 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1903 pair_query1903 holo_map192
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 43 43 0 0 40 43 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2720 ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2723 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 43
    40 43 192 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2723 ordered_query2723 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 40 43 40 192 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2921
    ordered_query2921 mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 40 40 0 0 43 40 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2924 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2921 (by decide +kernel) )) scalar063_06)

theorem coefficient_1903_2128 :
    rowColumnCheck integerGrams directData pair1903 2128 = true :=
  row_decoded_column integerGrams directData pair1903 pair2128 2128 pair_query2128.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair2128 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1903 pair2128 40 43 50 53 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1903.permutations
    pair_query2128.permutations (row_hnum_of_cached_queries integerGrams directData pair1903 pair2128 1903 2128 192 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1903
    pair_query2128 holo_map192 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 50 53 43 16 1 33 26 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2730 ordered_query3594 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1346 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 53 50 43 208 3 16 14 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2733 ordered_query3393 mixed_map208
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 50 53 40 208 3 17 15 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2931 ordered_query3591 mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0321 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 53 50 40 16 1 36 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2934 ordered_query3390
    First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1463 (by decide +kernel) )) scalar063_00)

theorem coefficient_1903_2253 :
    rowColumnCheck integerGrams directData pair1903 2253 = true :=
  row_decoded_column integerGrams directData pair1903 pair2253 2253 pair_query2253.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1903 pair2253 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1903 pair2253 40 43 60 63 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1903.permutations
    pair_query2253.permutations (row_hnum_of_cached_queries integerGrams directData pair1903 pair2253 1903 2253 192 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1903
    pair_query2253 holo_map192 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60 63 43 17 1 23 36 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2740 ordered_query4264 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0956 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 63 60 43 209 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2743 ordered_query4063 mixed_map209
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 60 63 40 209 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2941 ordered_query4261 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 43 63 60 40 17 1 26 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2944 ordered_query4060
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1073 (by decide +kernel) )) scalar063_00)

theorem coefficient_1904_0019 :
    rowColumnCheck integerGrams directData pair1904 19 = true :=
  row_decoded_column integerGrams directData pair1904 pair0019 19 pair_query0019.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair0019 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1904 pair0019 40 44 0 19 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1904.permutations
    pair_query0019.permutations (row_hnum_of_cached_queries integerGrams directData pair1904 pair0019 1904 19 130 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1904
    pair_query0019 holo_map130 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 0 19 44 129 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2680 ordered_query1317 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    19 0 44 3 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2699 ordered_query0044 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 0 19 40 3 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2948 ordered_query1313 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 19 0 40 129 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2967 ordered_query0040 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) )) scalar063_04)

theorem coefficient_1904_0084 :
    rowColumnCheck integerGrams directData pair1904 84 = true :=
  row_decoded_column integerGrams directData pair1904 pair0084 84 pair_query0084.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair0084 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1904 pair0084 40 44 1 18 0 0 0 0 0 pair_query1904.permutations pair_query0084.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1904 pair0084 1904 84 130 2 5 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1904 pair_query0084 holo_map130 holo_dim2 holo_nums2 entry_holo2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    1 18 44 137 2 19 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2681 ordered_query1250 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 18 1 44 11 3 10 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2698 ordered_query0111 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 1 18 40 11 3 11 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2949 ordered_query1246 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 18 1 40 137 2 14 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2966 ordered_query0107 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_1904_0148 :
    rowColumnCheck integerGrams directData pair1904 148 = true :=
  row_decoded_column integerGrams directData pair1904 pair0148 148 pair_query0148.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair0148 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1904 pair0148 40 44 2 17 0 0 0 0 0 pair_query1904.permutations pair_query0148.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1904 pair0148 1904 148 130 2 5 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1904 pair_query0148 holo_map130 holo_dim2 holo_nums2 entry_holo2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    2 17 44 9 2 19 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2682 ordered_query1183 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0537 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 17 2 44 139 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2697 ordered_query0178 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 2 17 40 139 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2950 ordered_query1179 mixed_map139 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 17 2 40 9 2 14 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2965 ordered_query0174 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0400 (by decide +kernel) )) scalar065_10)

theorem coefficient_1904_0211 :
    rowColumnCheck integerGrams directData pair1904 211 = true :=
  row_decoded_column integerGrams directData pair1904 pair0211 211 pair_query0211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair0211 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1904 pair0211 40 44 3 16 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1904.permutations
    pair_query0211.permutations (row_hnum_of_cached_queries integerGrams directData pair1904 pair0211 1904 211 130 2 5 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1904
    pair_query0211 holo_map130 holo_dim2 holo_nums2 entry_holo2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 3 16 44 1 1 13 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2683 ordered_query1116 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0527 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 16 3 44 131 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2696 ordered_query0245 mixed_map131 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 3 16 40 131 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2951 ordered_query1112 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    16 3 40 1 1 17 3 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2964 ordered_query0241 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0683 (by decide +kernel) )) scalar063_03)

theorem coefficient_1904_0461 :
    rowColumnCheck integerGrams directData pair1904 461 = true :=
  row_decoded_column integerGrams directData pair1904 pair0461 461 pair_query0461.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair0461 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1904 pair0461 40 44 7 20 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1904.permutations
    pair_query0461.permutations (row_hnum_of_cached_queries integerGrams directData pair1904 pair0461 1904 461 130 2 5 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1904
    pair_query0461 holo_map130 holo_dim2 holo_nums2 entry_holo2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 7 20 44 5 2 13 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2687 ordered_query1384 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    20 7 44 135 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2700 ordered_query0513 mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 7 20 40 135 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2955
    ordered_query1380 mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 20 7 40 5 2 14 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2968 ordered_query0509 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0396
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1904_0692 :
    rowColumnCheck integerGrams directData pair1904 692 = true :=
  row_decoded_column integerGrams directData pair1904 pair0692 692 pair_query0692.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair0692 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1904 pair0692 40 44 11 21 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1904.permutations
    pair_query0692.permutations (row_hnum_of_cached_queries integerGrams directData pair1904 pair0692 1904 692 130 2 5 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1904
    pair_query0692 holo_map130 holo_dim2 holo_nums2 entry_holo2_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 11 21 44 69 2 13 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2691 ordered_query1451 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    21 11 44 199 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2701 ordered_query0781 mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 11 21 40 199 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2959
    ordered_query1447 mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 21 11 40 69 2 14 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2969 ordered_query0777 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0396
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1904_0907 :
    rowColumnCheck integerGrams directData pair1904 907 = true :=
  row_decoded_column integerGrams directData pair1904 pair0907 907 pair_query0907.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair0907 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1904 pair0907 40 44 15 22 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1904.permutations
    pair_query0907.permutations (row_hnum_of_cached_queries integerGrams directData pair1904 pair0907 1904 907 130 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1904
    pair_query0907 holo_map130 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 15 22 44 65 2 13 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2695 ordered_query1518 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0369 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    22 15 44 195 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2702 ordered_query1049 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 15 22 40 195 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2963
    ordered_query1514 mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 22 15 40 65 2 14 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2970 ordered_query1045 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0396
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1904_1298 :
    rowColumnCheck integerGrams directData pair1904 1298 = true :=
  row_decoded_column integerGrams directData pair1904 pair1298 1298 pair_query1298.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair1298 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1904 pair1298 40 44 23 33 0 0 0 0 0 pair_query1904.permutations pair_query1298.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1904 pair1298 1904 1298 130 2 5 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1904 pair_query1298 holo_map130 holo_dim2 holo_nums2 entry_holo2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    23 33 44 163 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2703 ordered_query2255 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 33 23 44 33 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2713 ordered_query1585 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 23 33 40 33 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2971 ordered_query2251
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 33 23 40 163 3 12 1 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2981 ordered_query1581 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1904_1340 :
    rowColumnCheck integerGrams directData pair1904 1340 = true :=
  row_decoded_column integerGrams directData pair1904 pair1340 1340 pair_query1340.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair1340 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1904 pair1340 40 44 24 32 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1904.permutations
    pair_query1340.permutations (row_hnum_of_cached_queries integerGrams directData pair1904 pair1340 1904 1340 130 2 5 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1904
    pair_query1340 holo_map130 holo_dim2 holo_nums2 entry_holo2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 24 32 44 171 3 10 6 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2704 ordered_query2188 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 32 24 44 41 3 10 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2712 ordered_query1652
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 24 32 40 41 3 13 3 18 (-1) 1
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2972 ordered_query2184 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 32 24 40 171 3 12 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query2980 ordered_query1648 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) )) scalar063_02)

theorem coefficient_1904_1381 :
    rowColumnCheck integerGrams directData pair1904 1381 = true :=
  row_decoded_column integerGrams directData pair1904 pair1381 1381 pair_query1381.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair1381 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1904
    pair1381 40 44 25 31 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1904.permutations pair_query1381.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1904 pair1381 1904 1381 130 2 5 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1904 pair_query1381 holo_map130
    holo_dim2 holo_nums2 entry_holo2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 25 31 44 43 3 10 6 18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2705 ordered_query2121 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 31 25 44 169 3 10 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2711 ordered_query1719 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 25 31 40 169 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2973
    ordered_query2117 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 31 25 40 43 3 12 3 18
    (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2979 ordered_query1715 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1904_1421 :
    rowColumnCheck integerGrams directData pair1904 1421 = true :=
  row_decoded_column integerGrams directData pair1904 pair1421 1421 pair_query1421.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair1421 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1904 pair1421 40 44 26 30 0 0 0 0 0 pair_query1904.permutations pair_query1421.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1904 pair1421 1904 1421 130 2 5 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1904 pair_query1421 holo_map130 holo_dim2 holo_nums2 entry_holo2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    26 30 44 35 2 13 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2706 ordered_query2054 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 30 26 44 161 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2710 ordered_query1786 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 26 30 40 161 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2974 ordered_query2050
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 30 26 40 35 2 18 4 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2978 ordered_query1782 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )) scalar065_10)

theorem coefficient_1904_1904 :
    rowColumnCheck integerGrams directData pair1904 1904 = true :=
  row_decoded_column integerGrams directData pair1904 pair1904 1904 pair_query1904.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair1904 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1904
    pair1904 40 44 40 44 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1904.permutations pair_query1904.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1904 pair1904 1904 1904 130 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1904 pair_query1904 holo_map130
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 44 44 0 0 40 44 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2720 ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2724 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 44
    40 44 130 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2724 ordered_query2724 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 40 44 40 130 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2988
    ordered_query2988 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 44 40 40 0 0 44 40 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2992 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2988 (by decide +kernel) )) scalar063_06)

theorem coefficient_1904_2129 :
    rowColumnCheck integerGrams directData pair1904 2129 = true :=
  row_decoded_column integerGrams directData pair1904 pair2129 2129 pair_query2129.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair2129 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1904 pair2129 40 44 50 54 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1904.permutations
    pair_query2129.permutations (row_hnum_of_cached_queries integerGrams directData pair1904 pair2129 1904 2129 130 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1904
    pair_query2129 holo_map130 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 50 54 44 16 1 33 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2730 ordered_query3662 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1347 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 54 50 44 146 3 16 14 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2734 ordered_query3394
    First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 50 54 40 146 3 17 15 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2998 ordered_query3658 First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 54 50 40 16 1 37 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3002 ordered_query3390 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1503 (by decide +kernel) )) scalar063_00)

theorem coefficient_1904_2254 :
    rowColumnCheck integerGrams directData pair1904 2254 = true :=
  row_decoded_column integerGrams directData pair1904 pair2254 2254 pair_query2254.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1904 pair2254 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1904 pair2254 40 44 60 64 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1904.permutations
    pair_query2254.permutations (row_hnum_of_cached_queries integerGrams directData pair1904 pair2254 1904 2254 130 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1904
    pair_query2254 holo_map130 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60 64 44 17 1 23 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2740 ordered_query4332 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0957 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 64 60 44 147 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2744 ordered_query4064 mixed_map147
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 60 64 40 147 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3008 ordered_query4328 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 64 60 40 17 1 27 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3012 ordered_query4060
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1113 (by decide +kernel) )) scalar063_00)

theorem coefficient_1905_0026 :
    rowColumnCheck integerGrams directData pair1905 26 = true :=
  row_decoded_column integerGrams directData pair1905 pair0026 26 pair_query0026.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair0026 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1905 pair0026 40 45 0 26 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1905.permutations
    pair_query0026.permutations (row_hnum_of_cached_queries integerGrams directData pair1905 pair0026 1905 26 162 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1905
    pair_query0026 holo_map162 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 0 26 45 129 2 17 6 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2680 ordered_query1787 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0482 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    26 0 45 35 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2706 ordered_query0045 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 0 26 40 35 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3015 ordered_query1782 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 45 26 0 40 129 2 15 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3041 ordered_query0040 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0420 (by decide +kernel) )) scalar063_04)

theorem coefficient_1905_0091 :
    rowColumnCheck integerGrams directData pair1905 91 = true :=
  row_decoded_column integerGrams directData pair1905 pair0091 91 pair_query0091.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair0091 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1905 pair0091 40 45 1 25 0 0 0 0 0 pair_query1905.permutations pair_query0091.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1905 pair0091 1905 91 162 2 5 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1905 pair_query0091 holo_map162 holo_dim2 holo_nums2 entry_holo2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    1 25 45 137 2 19 6 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2681 ordered_query1720 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 25 1 45 43 3 10 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2705 ordered_query0112 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 1 25 40 43 3 11 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3016 ordered_query1715 mixed_map043 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 25 1 40 137 2 15 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3040 ordered_query0107 mixed_map137
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_1905_0155 :
    rowColumnCheck integerGrams directData pair1905 155 = true :=
  row_decoded_column integerGrams directData pair1905 pair0155 155 pair_query0155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair0155 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1905 pair0155 40 45 2 24 0 0 0 0 0 pair_query1905.permutations pair_query0155.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1905 pair0155 1905 155 162 2 5 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1905 pair_query0155 holo_map162 holo_dim2 holo_nums2 entry_holo2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    2 24 45 9 2 19 6 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2682 ordered_query1653 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0538 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 24 2 45 171 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2704 ordered_query0179 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 2 24 40 171 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3017 ordered_query1648 mixed_map171 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 24 2 40 9 2 15 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3039 ordered_query0174 mixed_map009
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0428 (by decide +kernel) )) scalar065_10)

theorem coefficient_1905_0218 :
    rowColumnCheck integerGrams directData pair1905 218 = true :=
  row_decoded_column integerGrams directData pair1905 pair0218 218 pair_query0218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair0218 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1905 pair0218 40 45 3 23 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1905.permutations
    pair_query0218.permutations (row_hnum_of_cached_queries integerGrams directData pair1905 pair0218 1905 218 162 2 5 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1905
    pair_query0218 holo_map162 holo_dim2 holo_nums2 entry_holo2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 3 23 45 1 1 13 8 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2683 ordered_query1586 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0528 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 23 3 45 163 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2703 ordered_query0246 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 3 23 40 163 3 11 1 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query3018 ordered_query1581 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45
    23 3 40 1 1 18 3 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3038 ordered_query0241 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0723 (by decide +kernel) )) scalar063_03)

theorem coefficient_1905_0468 :
    rowColumnCheck integerGrams directData pair1905 468 = true :=
  row_decoded_column integerGrams directData pair1905 pair0468 468 pair_query0468.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair0468 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1905 pair0468 40 45 7 27 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1905.permutations
    pair_query0468.permutations (row_hnum_of_cached_queries integerGrams directData pair1905 pair0468 1905 468 162 2 5 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1905
    pair_query0468 holo_map162 holo_dim2 holo_nums2 entry_holo2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 7 27 45 5 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2687 ordered_query1854 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    27 7 45 167 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2707 ordered_query0514 mixed_map167 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 7 27 40 167 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3022
    ordered_query1849 mixed_map167 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 27 7 40 5 2 15 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3042 ordered_query0509 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0424
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1905_0699 :
    rowColumnCheck integerGrams directData pair1905 699 = true :=
  row_decoded_column integerGrams directData pair1905 pair0699 699 pair_query0699.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair0699 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1905 pair0699 40 45 11 28 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1905.permutations
    pair_query0699.permutations (row_hnum_of_cached_queries integerGrams directData pair1905 pair0699 1905 699 162 2 5 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1905
    pair_query0699 holo_map162 holo_dim2 holo_nums2 entry_holo2_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 11 28 45 69 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2691 ordered_query1921 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    28 11 45 231 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2708 ordered_query0782 mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 11 28 40 231 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3026
    ordered_query1916 mixed_map231 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 28 11 40 69 2 15 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3043 ordered_query0777 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0424
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1905_0914 :
    rowColumnCheck integerGrams directData pair1905 914 = true :=
  row_decoded_column integerGrams directData pair1905 pair0914 914 pair_query0914.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair0914 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1905 pair0914 40 45 15 29 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1905.permutations
    pair_query0914.permutations (row_hnum_of_cached_queries integerGrams directData pair1905 pair0914 1905 914 162 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1905
    pair_query0914 holo_map162 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 15 29 45 65 2 13 6 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2695 ordered_query1988 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0370 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    29 15 45 227 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2709 ordered_query1050 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 15 29 40 227 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3030
    ordered_query1983 mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 29 15 40 65 2 15 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3044 ordered_query1045 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0424
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1905_0969 :
    rowColumnCheck integerGrams directData pair1905 969 = true :=
  row_decoded_column integerGrams directData pair1905 pair0969 969 pair_query0969.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair0969 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1905 pair0969 40 45 16 33 0 0 0 0 0 pair_query1905.permutations pair_query0969.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1905 pair0969 1905 969 162 2 5 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1905 pair_query0969 holo_map162 holo_dim2 holo_nums2 entry_holo2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 16 33 45 131 3 8 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2696 ordered_query2256 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 33 16 45 33 2 13 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2713 ordered_query1117 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 16 33 40 33 2 18 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3031 ordered_query2251
    First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 33 16 40 131 3 12 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3048 ordered_query1112 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) )) scalar065_10)

theorem coefficient_1905_1018 :
    rowColumnCheck integerGrams directData pair1905 1018 = true :=
  row_decoded_column integerGrams directData pair1905 pair1018 1018 pair_query1018.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair1018 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1905
    pair1018 40 45 17 32 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1905.permutations pair_query1018.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1905 pair1018 1905 1018 162 2 5 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1905 pair_query1018 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 17 32 45 139 3 10 6 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2697 ordered_query2189 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 32 17 45 41 3 10 6 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2712 ordered_query1184 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 17 32 40 41 3 12 3 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3032
    ordered_query2184 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 32 17 40 139 3 12 3
    18 1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3047 ordered_query1179 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1905_1066 :
    rowColumnCheck integerGrams directData pair1905 1066 = true :=
  row_decoded_column integerGrams directData pair1905 pair1066 1066 pair_query1066.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair1066 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1905 pair1066 40 45 18 31 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1905.permutations
    pair_query1066.permutations (row_hnum_of_cached_queries integerGrams directData pair1905 pair1066 1905 1066 162 2 5 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1905
    pair_query1066 holo_map162 holo_dim2 holo_nums2 entry_holo2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 18 31 45 11 3 10 6 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2698 ordered_query2122 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    31 18 45 169 3 10 6 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2711 ordered_query1251 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0186 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 18 31 40 169 3 12 3 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3033 ordered_query2117 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 45 31 18 40 11 3 12 3 18 1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3046 ordered_query1246 mixed_map011 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0219 (by decide +kernel) )) scalar063_02)

theorem coefficient_1905_1113 :
    rowColumnCheck integerGrams directData pair1905 1113 = true :=
  row_decoded_column integerGrams directData pair1905 pair1113 1113 pair_query1113.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair1113 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1905 pair1113 40 45 19 30 0 0 0 0 0 pair_query1905.permutations pair_query1113.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1905 pair1113 1905 1113 162 2 5 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1905 pair_query1113 holo_map162 holo_dim2 holo_nums2 entry_holo2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 19 30 45 3 2 13 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2699 ordered_query2055 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0373 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 30 19 45 161 3 8 6 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2710 ordered_query1318 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0150 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 19 30 40 161 3 12 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3034 ordered_query2050
    First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0217 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 30 19 40 3 2 18 4 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3045 ordered_query1313 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0508 (by decide +kernel) )) scalar065_10)

theorem coefficient_1905_1905 :
    rowColumnCheck integerGrams directData pair1905 1905 = true :=
  row_decoded_column integerGrams directData pair1905 pair1905 1905 pair_query1905.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair1905 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1905
    pair1905 40 45 40 45 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1905.permutations pair_query1905.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1905 pair1905 1905 1905 162 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1905 pair_query1905 holo_map162
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 45 45 0 0 40 45 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2720 ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2725 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 45
    40 45 162 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2725 ordered_query2725 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 40 45 40 162 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query3055
    ordered_query3055 mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 45 40 40 0 0 45 40 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3060 ordered_query2720 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3055 (by decide +kernel) )) scalar063_06)

theorem coefficient_1905_2130 :
    rowColumnCheck integerGrams directData pair1905 2130 = true :=
  row_decoded_column integerGrams directData pair1905 pair2130 2130 pair_query2130.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair2130 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1905 pair2130 40 45 50 55 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1905.permutations
    pair_query2130.permutations (row_hnum_of_cached_queries integerGrams directData pair1905 pair2130 1905 2130 162 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1905
    pair_query2130 holo_map162 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 50 55 45 16 1 33 28 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2730 ordered_query3730 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1348 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 55 50 45 178 3 16 14 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2735 ordered_query3395
    First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 50 55 40 178 3 17 15 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3065 ordered_query3725 First066Data.first066_mixed_map178 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 55 50 40 16 1 38 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3070 ordered_query3390 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1543 (by decide +kernel) )) scalar063_00)

theorem coefficient_1905_2255 :
    rowColumnCheck integerGrams directData pair1905 2255 = true :=
  row_decoded_column integerGrams directData pair1905 pair2255 2255 pair_query2255.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1905 pair2255 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1905 pair2255 40 45 60 65 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1905.permutations
    pair_query2255.permutations (row_hnum_of_cached_queries integerGrams directData pair1905 pair2255 1905 2255 162 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1905
    pair_query2255 holo_map162 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60 65 45 17 1 23 38 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2740 ordered_query4400 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0958 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 65 60 45 179 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2745 ordered_query4065 mixed_map179
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 60 65 40 179 3 15 17 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3075 ordered_query4395 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0287 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 45 65 60 40 17 1 28 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query3080 ordered_query4060
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1153 (by decide +kernel) )) scalar063_00)

theorem coefficient_1906_0033 :
    rowColumnCheck integerGrams directData pair1906 33 = true :=
  row_decoded_column integerGrams directData pair1906 pair0033 33 pair_query0033.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair0033 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1906 pair0033 40 46 0 33 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1906.permutations
    pair_query0033.permutations (row_hnum_of_cached_queries integerGrams directData pair1906 pair0033 1906 33 160 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1906
    pair_query0033 holo_map160 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 0 33 46 129 2 17 7 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2680 ordered_query2257 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0483 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    33 0 46 33 2 13 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2713 ordered_query0046 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0364 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 0 33 40 33 2 17 4 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query3082 ordered_query2251 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0480 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 33 0 40 129 2 16 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query3115 ordered_query0040 mixed_map129 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0448 (by decide +kernel) )) scalar063_04)

theorem coefficient_1906_0098 :
    rowColumnCheck integerGrams directData pair1906 98 = true :=
  row_decoded_column integerGrams directData pair1906 pair0098 98 pair_query0098.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair0098 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1906 pair0098 40 46 1 32 0 0 0 0 0 pair_query1906.permutations pair_query0098.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1906 pair0098 1906 98 160 2 5 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1906 pair_query0098 holo_map160 holo_dim2 holo_nums2 entry_holo2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    1 32 46 137 2 19 7 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2681 ordered_query2190 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 32 1 46 41 3 10 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2712 ordered_query0113 First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 1 32 40 41 3 11 3 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3083 ordered_query2184
    First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 32 1 40 137 2 16 8 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3114 ordered_query0107 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_1906_0162 :
    rowColumnCheck integerGrams directData pair1906 162 = true :=
  row_decoded_column integerGrams directData pair1906 pair0162 162 pair_query0162.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair0162 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1906 pair0162 40 46 2 31 0 0 0 0 0 pair_query1906.permutations pair_query0162.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1906 pair0162 1906 162 160 2 5 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1906 pair_query0162 holo_map160 holo_dim2 holo_nums2 entry_holo2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    2 31 46 9 2 19 7 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2682 ordered_query2123 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0539 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 31 2 46 169 3 10 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2711 ordered_query0180 First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0180 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 2 31 40 169 3 11 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3084 ordered_query2117
    First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0201 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 31 2 40 9 2 16 8 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3113 ordered_query0174 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0456 (by decide +kernel) )) scalar065_10)

theorem coefficient_1906_0225 :
    rowColumnCheck integerGrams directData pair1906 225 = true :=
  row_decoded_column integerGrams directData pair1906 pair0225 225 pair_query0225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair0225 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1906 pair0225 40 46 3 30 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1906.permutations
    pair_query0225.permutations (row_hnum_of_cached_queries integerGrams directData pair1906 pair0225 1906 225 160 2 5 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1906
    pair_query0225 holo_map160 holo_dim2 holo_nums2 entry_holo2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 3 30 46 1 1 13 9 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query2683 ordered_query2056 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0529 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 40 30 3 46 161 3 8 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query2710 ordered_query0247 First066Data.first066_mixed_map161
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 3 30 40 161 3 11 1 18 1 1 (-31067375020577560669109377545)
    (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query3085 ordered_query2050 First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0199 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 30 3 40 1 1 19 3 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query3112 ordered_query0241 First066Data.first066_mixed_map001
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0763 (by decide +kernel) )) scalar063_03)

theorem coefficient_1906_0475 :
    rowColumnCheck integerGrams directData pair1906 475 = true :=
  row_decoded_column integerGrams directData pair1906 pair0475 475 pair_query0475.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair0475 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1906 pair0475 40 46 7 34 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1906.permutations
    pair_query0475.permutations (row_hnum_of_cached_queries integerGrams directData pair1906 pair0475 1906 475 160 2 5 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1906
    pair_query0475 holo_map160 holo_dim2 holo_nums2 entry_holo2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 7 34 46 5 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2687 ordered_query2324 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    34 7 46 165 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2714 ordered_query0515 mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 7 34 40 165 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3089
    ordered_query2318 mixed_map165 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 34 7 40 5 2 16 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3116 ordered_query0509 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0452
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1906_0706 :
    rowColumnCheck integerGrams directData pair1906 706 = true :=
  row_decoded_column integerGrams directData pair1906 pair0706 706 pair_query0706.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair0706 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1906 pair0706 40 46 11 35 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1906.permutations
    pair_query0706.permutations (row_hnum_of_cached_queries integerGrams directData pair1906 pair0706 1906 706 160 2 5 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1906
    pair_query0706 holo_map160 holo_dim2 holo_nums2 entry_holo2_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 11 35 46 69 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2691 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    35 11 46 229 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2715 ordered_query0783 mixed_map229 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 11 35 40 229 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3093
    ordered_query2385 mixed_map229 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 35 11 40 69 2 16 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3117 ordered_query0777 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0452
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1906_0921 :
    rowColumnCheck integerGrams directData pair1906 921 = true :=
  row_decoded_column integerGrams directData pair1906 pair0921 921 pair_query0921.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair0921 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1906 pair0921 40 46 15 36 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1906.permutations
    pair_query0921.permutations (row_hnum_of_cached_queries integerGrams directData pair1906 pair0921 1906 921 160 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1906
    pair_query0921 holo_map160 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 15 36 46 65 2 13 7 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query2695 ordered_query2458 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0371 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    36 15 46 225 4 3 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2716 ordered_query1051 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 15 36 40 225 4 5 2 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query3097
    ordered_query2452 mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 36 15 40 65 2 16 4 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query3118 ordered_query1045 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0452
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1906_0962 :
    rowColumnCheck integerGrams directData pair1906 962 = true :=
  row_decoded_column integerGrams directData pair1906 pair0962 962 pair_query0962.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair0962 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1906 pair0962 40 46 16 26 0 0 0 0 0 pair_query1906.permutations pair_query0962.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1906 pair0962 1906 962 160 2 5 11 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1906 pair_query0962 holo_map160 holo_dim2 holo_nums2 entry_holo2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 16 26 46 131 3 8 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2696 ordered_query1788 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0149 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 26 16 46 35 2 13 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2706 ordered_query1118 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 16 26 40 35 2 19 4 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3098 ordered_query1782
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 26 16 40 131 3 13 1 18 1 1 0 0
    IntegerQuarticData.mixed3 ordered_query3108 ordered_query1112 mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) )) scalar065_10)

theorem coefficient_1906_1011 :
    rowColumnCheck integerGrams directData pair1906 1011 = true :=
  row_decoded_column integerGrams directData pair1906 pair1011 1011 pair_query1011.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair1011 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1906 pair1011 40 46 17 25 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1906.permutations
    pair_query1011.permutations (row_hnum_of_cached_queries integerGrams directData pair1906 pair1011 1906 1011 160 2 5 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1906
    pair_query1011 holo_map160 holo_dim2 holo_nums2 entry_holo2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 17 25 46 139 3 10 5 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query2697 ordered_query1721 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    25 17 46 43 3 10 5 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2705 ordered_query1185 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 17 25 40 43 3 13 3 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3099
    ordered_query1715 mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 25 17 40 139 3 13 3 18 1 (-1)
    11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3107 ordered_query1179 mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237
    (by decide +kernel) )) scalar063_02)

theorem coefficient_1906_1059 :
    rowColumnCheck integerGrams directData pair1906 1059 = true :=
  row_decoded_column integerGrams directData pair1906 pair1059 1059 pair_query1059.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair1059 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1906
    pair1059 40 46 18 24 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1906.permutations pair_query1059.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1906 pair1059 1906 1059 160 2 5 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1906 pair_query1059 holo_map160
    holo_dim2 holo_nums2 entry_holo2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 18 24 46 11 3 10 5 18 1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query2698 ordered_query1654 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 24 18 46 171 3 10 5 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2704 ordered_query1252 mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0185
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 18 24 40 171 3 13 3 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3100 ordered_query1648
    mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 24 18 40 11 3 13 3 18 1 1 11852506673156797882089775920
    11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3106 ordered_query1246 mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0237 (by decide +kernel) )) scalar063_01)

theorem coefficient_1906_1106 :
    rowColumnCheck integerGrams directData pair1906 1106 = true :=
  row_decoded_column integerGrams directData pair1906 pair1106 1106 pair_query1106.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair1106 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1906 pair1106 40 46 19 23 0 0 0 0 0 pair_query1906.permutations pair_query1106.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1906 pair1106 1906 1106 160 2 5 10 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1906 pair_query1106 holo_map160 holo_dim2 holo_nums2 entry_holo2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 19 23 46 3 2 13 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2699 ordered_query1587 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0372 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 23 19 46 163 3 8 5 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2703 ordered_query1319 mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 19 23 40 163 3 13 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3101 ordered_query1581 mixed_map163 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0235 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 23 19 40 3 2 19 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3105 ordered_query1313
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0536 (by decide +kernel) )) scalar065_10)

theorem coefficient_1906_1906 :
    rowColumnCheck integerGrams directData pair1906 1906 = true :=
  row_decoded_column integerGrams directData pair1906 pair1906 1906 pair_query1906.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair1906 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1906
    pair1906 40 46 40 46 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1906.permutations pair_query1906.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1906 pair1906 1906 1906 160 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1906 pair_query1906 holo_map160
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 40 46 46 0 0 40 46 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query2720 ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2726 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 46
    40 46 160 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2726 ordered_query2726 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 40 46 40 160 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query3122 ordered_query3122 First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 46 40 40 0 0 46 40 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query3128 ordered_query2720 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3122 (by decide +kernel) )) scalar063_06)

theorem coefficient_1906_2131 :
    rowColumnCheck integerGrams directData pair1906 2131 = true :=
  row_decoded_column integerGrams directData pair1906 pair2131 2131 pair_query2131.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair2131 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1906 pair2131 40 46 50 56 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1906.permutations
    pair_query2131.permutations (row_hnum_of_cached_queries integerGrams directData pair1906 pair2131 1906 2131 160 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1906
    pair_query2131 holo_map160 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 50 56 46 16 1 33 29 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2730 ordered_query3798 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1349 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 56 50 46 176 3 16 14 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2736 ordered_query3396
    First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0302 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 50 56 40 176 3 17 15 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3132 ordered_query3792 First066Data.first066_mixed_map176 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0321 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 56 50 40 16 1 39 23 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3138 ordered_query3390 First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1583 (by decide +kernel) )) scalar063_00)

theorem coefficient_1906_2256 :
    rowColumnCheck integerGrams directData pair1906 2256 = true :=
  row_decoded_column integerGrams directData pair1906 pair2256 2256 pair_query2256.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1906 pair2256 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1906 pair2256 40 46 60 66 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1906.permutations
    pair_query2256.permutations (row_hnum_of_cached_queries integerGrams directData pair1906 pair2256 1906 2256 160 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1906
    pair_query2256 holo_map160 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 60 66 46 17 1 23 39 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2740 ordered_query4468 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0959 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 66 60 46 177 3 14 16 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2746 ordered_query4066
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0268 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 60 66 40 177 3 15 17 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query3142 ordered_query4462 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0287 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 66 60 40 17 1 29 33 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query3148 ordered_query4060 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1193 (by decide +kernel) )) scalar063_00)

theorem coefficient_1907_0060 :
    rowColumnCheck integerGrams directData pair1907 60 = true :=
  row_decoded_column integerGrams directData pair1907 pair0060 60 pair_query0060.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1907 pair0060 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1907 pair0060 40 47 0 60 0 0 0 0 0 pair_query1907.permutations pair_query0060.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1907 pair0060 1907 60 144 2 10 0 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1907 pair_query0060 holo_map144 holo_dim2 holo_nums2 entry_holo2_0140 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    0 60 47 129 2 17 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2680 ordered_query4067 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0501 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 60 0 47 17 1 23 0 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2740 ordered_query0047 First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0920 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 0 60 40 17 1 10 33 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3149 ordered_query4060
    First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0433 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 60 0 40 129 2 20 0 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3209 ordered_query0040 mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0560 (by decide +kernel) )) scalar065_10)

theorem coefficient_1907_0125 :
    rowColumnCheck integerGrams directData pair1907 125 = true :=
  row_decoded_column integerGrams directData pair1907 pair0125 125 pair_query0125.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1907 pair0125 23865452385123749400000000000 0 (-4) (181455657647865285794310501300 +
    ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1907 pair0125 40 47 1 59 181455657647865285794310501300 (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165) pair_query1907.permutations
    pair_query0125.permutations (row_hnum_of_cached_queries integerGrams directData pair1907 pair0125 1907 125 144 2 10 9 14 (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300 _ _ IntegerQuarticData.holo2 pair_query1907
    pair_query0125 holo_map144 holo_dim2 holo_nums2 entry_holo2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 1 59 47 137 2 19 25 28 (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675)
    IntegerQuarticData.mixed2 ordered_query2681 ordered_query4000 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    59 1 47 25 2 23 1 28 (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query2739 ordered_query0114 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0645 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 1 59 40 25 2 10 26 28 1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2 ordered_query3150
    ordered_query3993 mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 59 1 40 137 2 20 8 28 1 (-1)
    34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2 ordered_query3208 ordered_query0107 mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568
    (by decide +kernel) )) scalar056_03)

theorem coefficient_1907_0189 :
    rowColumnCheck integerGrams directData pair1907 189 = true :=
  row_decoded_column integerGrams directData pair1907 pair0189 189 pair_query0189.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1907 pair0189 23865452385123749400000000000 0 4 ((-181455657647865285794310501300) +
    (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1907
    pair0189 40 47 2 58 (-181455657647865285794310501300) 34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165 pair_query1907.permutations pair_query0189.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1907 pair0189 1907 189 144 2 10 8 14 (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300) _ _ IntegerQuarticData.holo2 pair_query1907 pair_query0189
    holo_map144 holo_dim2 holo_nums2 entry_holo2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40 2 58 47 9 2 19 25 28 1 1 34242231940427512342629963675 34242231940427512342629963675
    IntegerQuarticData.mixed2 ordered_query2682 ordered_query3933 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0557 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 40
    58 2 47 153 2 23 1 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query2738 ordered_query0181 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0645 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 2 58 40 153 2 10 26 28 1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2 ordered_query3151
    ordered_query3926 mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0306 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 58 2 40 9 2 20 8 28 1 1
    34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2 ordered_query3207 ordered_query0174 mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0568
    (by decide +kernel) )) scalar056_08)

theorem coefficient_1907_0252 :
    rowColumnCheck integerGrams directData pair1907 252 = true :=
  row_decoded_column integerGrams directData pair1907 pair0252 252 pair_query0252.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1907 pair0252 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1907 pair0252 40 47 3 57 0 0 0 0 0 pair_query1907.permutations pair_query0252.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1907 pair0252 1907 252 144 2 10 1 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1907 pair_query0252 holo_map144 holo_dim2 holo_nums2 entry_holo2_0141 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 3 57 47 1 1 13 30 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query2683 ordered_query3866 First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0550 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 57 3 47 145 2 21 1 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2737 ordered_query0248 mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0589 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 3 57 40 145 2 10 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query3152 ordered_query3859 mixed_map145 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0304 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 57 3 40 1 1 20 3 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3206 ordered_query0241
    First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0803 (by decide +kernel) )) scalar065_10)

theorem coefficient_1907_0502 :
    rowColumnCheck integerGrams directData pair1907 502 = true :=
  row_decoded_column integerGrams directData pair1907 pair0502 502 pair_query0502.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1907 pair0502 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1907 pair0502 40 47 7 61 0 0 0 0 0 pair_query1907.permutations pair_query0502.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1907 pair0502 1907 502 144 2 10 2 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1907 pair_query0502 holo_map144 holo_dim2 holo_nums2 entry_holo2_0142 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 7 61 47 5 2 13 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2687 ordered_query4134 mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 61 7 47 149 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2741 ordered_query0516 mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 7 61 40 149 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3156 ordered_query4127 mixed_map149 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 61 7 40 5 2 20 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3210 ordered_query0509 mixed_map005
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )) scalar065_10)

theorem coefficient_1907_0733 :
    rowColumnCheck integerGrams directData pair1907 733 = true :=
  row_decoded_column integerGrams directData pair1907 pair0733 733 pair_query0733.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1907 pair0733 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1907 pair0733 40 47 11 62 0 0 0 0 0 pair_query1907.permutations pair_query0733.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1907 pair0733 1907 733 144 2 10 3 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1907 pair_query0733 holo_map144 holo_dim2 holo_nums2 entry_holo2_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 11 62 47 69 2 13 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2691 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 62 11 47 213 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2742 ordered_query0784 mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 11 62 40 213 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3160 ordered_query4194 mixed_map213 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 62 11 40 69 2 20 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3211 ordered_query0777 mixed_map069
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )) scalar065_10)

theorem coefficient_1907_0948 :
    rowColumnCheck integerGrams directData pair1907 948 = true :=
  row_decoded_column integerGrams directData pair1907 pair0948 948 pair_query0948.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1907 pair0948 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1907 pair0948 40 47 15 63 0 0 0 0 0 pair_query1907.permutations pair_query0948.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1907 pair0948 1907 948 144 2 10 4 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1907 pair_query0948 holo_map144 holo_dim2 holo_nums2 entry_holo2_0144 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 15 63 47 65 2 13 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2695 ordered_query4268 mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 63 15 47 209 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2743 ordered_query1052 mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 15 63 40 209 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3164 ordered_query4261 mixed_map209 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 63 15 40 65 2 20 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3212 ordered_query1045 mixed_map065
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )) scalar065_10)

theorem coefficient_1907_1147 :
    rowColumnCheck integerGrams directData pair1907 1147 = true :=
  row_decoded_column integerGrams directData pair1907 pair1147 1147 pair_query1147.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1907 pair1147 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1907 pair1147 40 47 19 64 0 0 0 0 0 pair_query1907.permutations pair_query1147.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1907 pair1147 1907 1147 144 2 10 5 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1907 pair_query1147 holo_map144 holo_dim2 holo_nums2 entry_holo2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 19 64 47 3 2 13 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2699 ordered_query4335 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 40 64 19 47 147 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2744 ordered_query1320 mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 19 64 40 147 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3168 ordered_query4328 mixed_map147 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 64 19 40 3 2 20 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3213 ordered_query1313
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )) scalar065_10)

theorem coefficient_1907_1456 :
    rowColumnCheck integerGrams directData pair1907 1456 = true :=
  row_decoded_column integerGrams directData pair1907 pair1456 1456 pair_query1456.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1907 pair1456 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1907 pair1456 40 47 26 65 0 0 0 0 0 pair_query1907.permutations pair_query1456.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1907 pair1456 1907 1456 144 2 10 6 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1907 pair_query1456 holo_map144 holo_dim2 holo_nums2 entry_holo2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 26 65 47 35 2 13 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2706 ordered_query4402 First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 40 65 26 47 179 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2745 ordered_query1789 mixed_map179 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 26 65 40 179 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3175 ordered_query4395 mixed_map179 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 65 26 40 35 2 20 4 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3214 ordered_query1782
    First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )) scalar065_10)

theorem coefficient_1907_1716 :
    rowColumnCheck integerGrams directData pair1907 1716 = true :=
  row_decoded_column integerGrams directData pair1907 pair1716 1716 pair_query1716.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1907 pair1716 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1907 pair1716 40 47 33 66 0 0 0 0 0 pair_query1907.permutations pair_query1716.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1907 pair1716 1907 1716 144 2 10 7 14 (-1) 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1907 pair_query1716 holo_map144 holo_dim2 holo_nums2 entry_holo2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData
    40 33 66 47 33 2 13 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2713 ordered_query4469 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0389 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 40 66 33 47 177 3 14 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2746 ordered_query2258 First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0254 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 33 66 40 177 3 7 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3182 ordered_query4462
    First066Data.first066_mixed_map177 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0143 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 66 33 40 33 2 20 4 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3215 ordered_query2251 First066Data.first066_mixed_map033 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0564 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
