/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch004.coefficient_1218_1171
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.CachedPart03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.CachedPart04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.CachedPart03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.CachedPart04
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

theorem coefficient_1218_1171 :
    rowColumnCheck integerGrams directData pair1218 1171 = true :=
  row_decoded_column integerGrams directData pair1218 pair1171 1171 pair_query1171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1171 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1218 pair1171 21 42 20 41 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1218.permutations
    pair_query1171.permutations (row_hnum_of_cached_queries integerGrams directData pair1218 pair1171 1218 1171 3 2 6 5 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1218
    pair_query1171 holo_map003 holo_dim2 holo_nums2 entry_holo2_0089 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20 41 42 64 1 24 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1427 ordered_query2789 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0997 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 41 20 42 67 3 3 4 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1448 ordered_query1382 mixed_map067
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 20 41 21 67 3 9 10 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2834 ordered_query2768 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 42 41 20 21 64 1 27 34 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2855 ordered_query1361 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1114 (by decide +kernel) )) scalar063_00)

theorem coefficient_1218_1218 :
    rowColumnCheck integerGrams directData pair1218 1218 = true :=
  row_decoded_column integerGrams directData pair1218 pair1218 1218 pair_query1218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1218 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1218
    pair1218 21 42 21 42 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1218.permutations pair_query1218.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1218 pair1218 1218 1218 3 2 6 6 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1218 holo_map003
    holo_dim2 holo_nums2 entry_holo2_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 42 42 0 0 21 42 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query2856 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1449 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 42
    21 42 3 2 6 6 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1449 ordered_query1449 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0174 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 21 42 21 3 2 15 15 28 1 1 17260538832813647151150019650 17260538832813647151150019650
    IntegerQuarticData.mixed2 ordered_query2835 ordered_query2835 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0435 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 42 42 21 21 0 0 42 21 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2856 ordered_query1428 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2835 (by decide +kernel) )) scalar063_06)

theorem coefficient_1218_1264 :
    rowColumnCheck integerGrams directData pair1218 1264 = true :=
  row_decoded_column integerGrams directData pair1218 pair1264 1264 pair_query1264.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1264 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1218 pair1264 21 42 22 43 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1218.permutations
    pair_query1264.permutations (row_hnum_of_cached_queries integerGrams directData pair1218 pair1264 1218 1264 3 2 6 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1218
    pair_query1264 holo_map003 holo_dim2 holo_nums2 entry_holo2_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 43 42 4 1 24 37 40 1 1 (-12567602871006323440400210565) (-12567602871006323440400210565)
    IntegerQuarticData.mixed1 ordered_query1429 ordered_query2923 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0997 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    43 22 42 7 3 3 4 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1450 ordered_query1516 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 22 43 21 7 3 9 10 18 1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2836
    ordered_query2902 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 43 22 21 4 1 27 34 40 1 1
    (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2857 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1114
    (by decide +kernel) )) scalar063_00)

theorem coefficient_1218_1311 :
    rowColumnCheck integerGrams directData pair1218 1311 = true :=
  row_decoded_column integerGrams directData pair1218 pair1311 1311 pair_query1311.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1311 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1218 pair1311 21 42 23 46 0 0 0 0 0 pair_query1218.permutations pair_query1311.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1218 pair1311 1218 1311 3 2 6 8 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1311 holo_map003 holo_dim2 holo_nums2 entry_holo2_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 23
    46 42 100 2 25 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1430 ordered_query3124 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 46 23 42 103 3 5 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1453 ordered_query1583 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0091 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 23 46 21 103 3 8 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2837 ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0157 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 46 23 21 100 2 5 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2860 ordered_query1562
    First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) )) scalar065_10)

theorem coefficient_1218_1590 :
    rowColumnCheck integerGrams directData pair1218 1590 = true :=
  row_decoded_column integerGrams directData pair1218 pair1590 1590 pair_query1590.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1590 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1218 pair1590 21 42 30 45 0 0 0 0 0 pair_query1218.permutations pair_query1590.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1218 pair1590 1218 1590 3 2 6 9 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1590 holo_map003 holo_dim2 holo_nums2 entry_holo2_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 30
    45 42 102 2 21 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1437 ordered_query3057 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 45 30 42 101 3 6 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1452 ordered_query2052 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0109 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 30 45 21 101 3 8 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2844 ordered_query3036
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0156 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 45 30 21 102 2 5 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query2859 ordered_query2031 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )) scalar065_10)

theorem coefficient_1218_2085 :
    rowColumnCheck integerGrams directData pair1218 2085 = true :=
  row_decoded_column integerGrams directData pair1218 pair2085 2085 pair_query2085.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair2085 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1218 pair2085 21 42 47 64 0 0 0 0 0 pair_query1218.permutations pair_query2085.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1218 pair2085 1218 2085 3 2 6 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1218 pair_query2085 holo_map003 holo_dim2 holo_nums2 entry_holo2_0094 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 47
    64 42 87 3 2 17 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1454 ordered_query4330 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0053 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 64 47 42 84 2 5 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1471 ordered_query3191 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0160 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 47 64 21 84 2 25 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2861 ordered_query4309
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0714 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 64 47 21 87 3 14 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query2878 ordered_query3170 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0259 (by decide +kernel) )) scalar065_10)

theorem coefficient_1218_2190 :
    rowColumnCheck integerGrams directData pair1218 2190 = true :=
  row_decoded_column integerGrams directData pair1218 pair2190 2190 pair_query2190.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair2190 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1218 pair2190 21 42 54 57 0 0 0 0 0 pair_query1218.permutations pair_query2190.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1218 pair2190 1218 2190 3 2 6 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1218 pair_query2190 holo_map003 holo_dim2 holo_nums2 entry_holo2_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54
    57 42 85 2 5 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1461 ordered_query3861 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0164 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 57 54 42 86 3 2 15 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1464 ordered_query3660 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 54 57 21 86 3 16 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2868 ordered_query3840
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 57 54 21 85 2 21 14 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query2871 ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0602 (by decide +kernel) )) scalar065_10)

theorem coefficient_1218_2211 :
    rowColumnCheck integerGrams directData pair1218 2211 = true :=
  row_decoded_column integerGrams directData pair1218 pair2211 2211 pair_query2211.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair2211 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1218 pair2211 21 42 55 66 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1218.permutations
    pair_query2211.permutations (row_hnum_of_cached_queries integerGrams directData pair1218 pair2211 1218 2211 3 2 6 12 14 1 1 (-48051782847867806071640896320) (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1218
    pair_query2211 holo_map003 holo_dim2 holo_nums2 entry_holo2_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 55 66 42 117 3 6 17 18 (-1) (-1) (-11852506673156797882089775920)
    (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1462 ordered_query4464 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0125 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 66 55 42 118 3 5 15 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1473 ordered_query3727
    First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0105 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 55 66 21 118 3 16 13 18 (-1) (-1)
    (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query2869 ordered_query4443 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0301 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 66 55 21 117 3 14 12 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
    ordered_query2880 ordered_query3706 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0264 (by decide +kernel) )) scalar063_02)

theorem coefficient_1218_2221 :
    rowColumnCheck integerGrams directData pair1218 2221 = true :=
  row_decoded_column integerGrams directData pair1218 pair2221 2221 pair_query2221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair2221 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1218
    pair2221 21 42 56 65 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1218.permutations pair_query2221.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1218 pair2221 1218 2221 3 2 6 13 14 1 1 48051782847867806071640896320 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1218 pair_query2221 holo_map003 holo_dim2
    holo_nums2 entry_holo2_0097 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 56 65 42 119 3 5 17 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1463 ordered_query4397 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0107 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 65 56 42 116 3 6 15 18
    (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1472 ordered_query3794 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0123 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 56 65 21 116 3 16 12 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2870
    ordered_query4376 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0300 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 42 65 56 21 119 3 14 13
    18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2879 ordered_query3773 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0265
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1219_0302 :
    rowColumnCheck integerGrams directData pair1219 302 = true :=
  row_decoded_column integerGrams directData pair1219 pair0302 302 pair_query0302.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair0302 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1219 pair0302 21 43 4 44 0 0 0 0 0 pair_query1219.permutations pair_query0302.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1219 pair0302 1219 302 7 3 3 0 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1219 pair_query0302 holo_map007 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 4 44
    43 66 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1411 ordered_query2991 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 44 4 43 69 2 5 8 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1451 ordered_query0311 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0148 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 4 44 21 69 2 19 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2885 ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0546 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 44 4 21 66 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2925 ordered_query0289 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0149 (by decide +kernel) )) scalar065_10)

theorem coefficient_1219_0977 :
    rowColumnCheck integerGrams directData pair1219 977 = true :=
  row_decoded_column integerGrams directData pair1219 pair0977 977 pair_query0977.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair0977 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1219 pair0977 21 43 16 41 0 0 0 0 0 pair_query1219.permutations pair_query0977.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1219 pair0977 1219 977 7 3 3 1 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1219 pair_query0977 holo_map007 holo_dim3 holo_nums3 entry_holo3_0028 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 41
    43 68 1 14 27 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query1423 ordered_query2790 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0587 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 41 16 43 67 3 3 1 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1448 ordered_query1115 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 16 41 21 67 3 8 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2897 ordered_query2768 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0154 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 41 16 21 68 1 37 4 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query2922 ordered_query1093 mixed_map068
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1484 (by decide +kernel) )) scalar065_10)

theorem coefficient_1219_1167 :
    rowColumnCheck integerGrams directData pair1219 1167 = true :=
  row_decoded_column integerGrams directData pair1219 pair1167 1167 pair_query1167.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair1167 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1219 pair1167 21 43 20 37 0 0 0 0 0 pair_query1219.permutations pair_query1167.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1219 pair1167 1219 1167 7 3 3 2 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1219 pair_query1167 holo_map007 holo_dim3 holo_nums3 entry_holo3_0029 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 20
    37 43 64 1 24 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1427 ordered_query2522 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0967 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 37 20 43 71 3 2 3 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1444 ordered_query1383 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0039 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 20 37 21 71 3 10 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query2901 ordered_query2500 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0187 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 37 20 21 64 1 17 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query2918 ordered_query1361
    mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0714 (by decide +kernel) )) scalar065_10)

theorem coefficient_1219_1219 :
    rowColumnCheck integerGrams directData pair1219 1219 = true :=
  row_decoded_column integerGrams directData pair1219 pair1219 1219 pair_query1219.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair1219 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1219
    pair1219 21 43 21 43 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1219.permutations pair_query1219.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1219 pair1219 1219 1219 7 3 3 3 9 1 1 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1219 pair_query1219 holo_map007 holo_dim3
    holo_nums3 entry_holo3_0030 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 43 43 0 0 21 43 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query1428
    ordered_query2924 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1450 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 43 21 43 7 3 3 3 18 1
    1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1450 ordered_query1450 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0057
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 21 43 21 7 3 10 10 18 1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query2902 ordered_query2902
    mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 43 21 21 0 0 43 21 67 1 1 5690296604711284224740761680
    5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query2924 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_2902 (by decide +kernel) ))
    scalar056_13)

theorem coefficient_1219_1263 :
    rowColumnCheck integerGrams directData pair1219 1263 = true :=
  row_decoded_column integerGrams directData pair1219 pair1263 1263 pair_query1263.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair1263 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1219
    pair1263 21 43 22 42 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1219.permutations pair_query1263.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1219 pair1263 1219 1263 7 3 3 4 9 1 1 (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1219 pair_query1263 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0031 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 22 42 43 4 1 24 27 40 1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
    ordered_query1429 ordered_query2857 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0987 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 42 22 43 3 2 6 7 28 1 1
    9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1449 ordered_query1517 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0175 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 22 42 21 3 2 16 15 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query2903
    ordered_query2835 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0463 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 42 22 21 4 1 37 34 40
    1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query2923 ordered_query1495 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1514
    (by decide +kernel) )) scalar036_01)

theorem coefficient_1219_1477 :
    rowColumnCheck integerGrams directData pair1219 1477 = true :=
  row_decoded_column integerGrams directData pair1219 pair1477 1477 pair_query1477.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair1477 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1219
    pair1477 21 43 27 46 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1219.permutations pair_query1477.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1219 pair1477 1219 1477 7 3 3 5 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1219 pair_query1477 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0032 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 27 46 43 96 2 26 14 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1434 ordered_query3125 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0742 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 46
    27 43 103 3 5 3 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1453 ordered_query1852 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0093 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 27 46 21 103 3 10 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2908
    ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 46 27 21 96 2 5 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2927 ordered_query1830 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0163 (by decide +kernel) )) scalar056_06)

theorem coefficient_1219_1728 :
    rowColumnCheck integerGrams directData pair1219 1728 = true :=
  row_decoded_column integerGrams directData pair1219 pair1728 1728 pair_query1728.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair1728 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1219 pair1728 21 43 34 45 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1219.permutations
    pair_query1728.permutations (row_hnum_of_cached_queries integerGrams directData pair1219 pair1728 1219 1728 7 3 3 6 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1219
    pair_query1728 holo_map007 holo_dim3 holo_nums3 entry_holo3_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 34 45 43 98 2 22 14 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1441 ordered_query3058 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0630 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    45 34 43 101 3 6 3 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1452 ordered_query2321 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0111 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 34 45 21 101 3 10 12 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query2915 ordered_query3036 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0192 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 43 45 34 21 98 2 5 27 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2926 ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0167 (by decide +kernel) )) scalar056_02)

theorem coefficient_1219_2155 :
    rowColumnCheck integerGrams directData pair1219 2155 = true :=
  row_decoded_column integerGrams directData pair1219 pair2155 2155 pair_query2155.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair2155 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1219 pair2155 21 43 51 64 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1219.permutations
    pair_query2155.permutations (row_hnum_of_cached_queries integerGrams directData pair1219 pair2155 1219 2155 7 3 3 7 9 1 1 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1219
    pair_query2155 holo_map007 holo_dim3 holo_nums3 entry_holo3_0034 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 51 64 43 83 3 3 17 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1458 ordered_query4331 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0071 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 64 51 43 84 2 5 22 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1471 ordered_query3460
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0162 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 51 64 21 84 2 27 14 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query2932 ordered_query4309 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0770 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 64 51 21 83 3 14 10 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query2945 ordered_query3438 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0262 (by decide +kernel) )) scalar056_01)

theorem coefficient_1219_2194 :
    rowColumnCheck integerGrams directData pair1219 2194 = true :=
  row_decoded_column integerGrams directData pair1219 pair2194 2194 pair_query2194.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair2194 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1219
    pair2194 21 43 54 61 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1219.permutations pair_query2194.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1219 pair2194 1219 2194 7 3 3 8 9 1 1 (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1219 pair_query2194 holo_map007
    holo_dim3 holo_nums3 entry_holo3_0035 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54 61 43 85 2 5 26 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1461 ordered_query4130 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0166 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 61 54 43 82 3 3 15 18
    (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1468 ordered_query3661 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0069 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 54 61 21 82 3 16 10 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query2935
    ordered_query4108 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0298 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 43 61 54 21 85 2 23 14
    28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query2942 ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0658
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1220_0042 :
    rowColumnCheck integerGrams directData pair1220 42 = true :=
  row_decoded_column integerGrams directData pair1220 pair0042 42 pair_query0042.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0042 23865452385123749400000000000 0 4 ((-83152614785133090318484517154) +
    ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1220 pair0042 21 44 0 42 (-83152614785133090318484517154) (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229) pair_query1220.permutations
    pair_query0042.permutations (row_hnum_of_cached_queries integerGrams directData pair1220 pair0042 1220 42 69 2 5 0 14 1 1 (-83152614785133090318484517154) (-83152614785133090318484517154) _ _ IntegerQuarticData.holo2 pair_query1220
    pair_query0042 holo_map069 holo_dim2 holo_nums2 entry_holo2_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 0 42 44 70 2 17 5 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query1407 ordered_query2858 mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0481 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    42 0 44 3 2 6 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query1449 ordered_query0044 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0168 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 0 42 21 3 2 17 15 28 1 1 (-3077298693035345688689974194) (-3077298693035345688689974194)
    IntegerQuarticData.mixed2 ordered_query2948 ordered_query2835 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0491 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 42 0 21 70 2 14 0 28 1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2 ordered_query2990 ordered_query0021 mixed_map070 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0392 (by decide +kernel) )) scalar063_04)

theorem coefficient_1220_0301 :
    rowColumnCheck integerGrams directData pair1220 301 = true :=
  row_decoded_column integerGrams directData pair1220 pair0301 301 pair_query0301.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0301 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1220 pair0301 21 44 4 43 0 0 0 0 0 pair_query1220.permutations pair_query0301.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1220 pair0301 1220 301 69 2 5 8 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1220 pair_query0301 holo_map069 holo_dim2 holo_nums2 entry_holo2_0078 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    4 43 44 66 2 18 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1411 ordered_query2925 mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 43 4 44 7 3 3 0 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1450 ordered_query0312 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 4 43 21 7 3 11 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query2952 ordered_query2902 mixed_map007 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 43 4 21 66 2 14 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query2991 ordered_query0289 mixed_map066
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_1220_0537 :
    rowColumnCheck integerGrams directData pair1220 537 = true :=
  row_decoded_column integerGrams directData pair1220 pair0537 537 pair_query0537.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0537 23865452385123749400000000000 0 4 ((-63257466758606961863604726690) +
    (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1220 pair0537 21 44 8 37 (-63257466758606961863604726690) 14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890 pair_query1220.permutations
    pair_query0537.permutations (row_hnum_of_cached_queries integerGrams directData pair1220 pair0537 1220 537 69 2 5 1 14 1 1 (-63257466758606961863604726690) (-63257466758606961863604726690) _ _ IntegerQuarticData.holo2 pair_query1220
    pair_query0537 holo_map069 holo_dim2 holo_nums2 entry_holo2_0071 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 8 37 44 2 1 15 7 40 1 1 14965203629633542800911740890 14965203629633542800911740890
    IntegerQuarticData.mixed1 ordered_query1415 ordered_query2523 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0607 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 37 8 44 71 3 2 0 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3 ordered_query1444 ordered_query0580 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0036 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 8 37 21 71 3 11 7 18 1 1 (-31067375020577560669109377545) (-31067375020577560669109377545)
    IntegerQuarticData.mixed3 ordered_query2956 ordered_query2500 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0205 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44
    37 8 21 2 1 17 5 40 1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1 ordered_query2985 ordered_query0557 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_0685 (by decide +kernel) )) scalar063_03)

theorem coefficient_1220_0596 :
    rowColumnCheck integerGrams directData pair1220 596 = true :=
  row_decoded_column integerGrams directData pair1220 pair0596 596 pair_query0596.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0596 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1220 pair0596 21 44 9 38 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1220.permutations
    pair_query0596.permutations (row_hnum_of_cached_queries integerGrams directData pair1220 pair0596 1220 596 69 2 5 2 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1220
    pair_query0596 holo_map069 holo_dim2 holo_nums2 entry_holo2_0072 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 9 38 44 10 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1416 ordered_query2590 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    38 9 44 79 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1445 ordered_query0647 mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 9 38 21 79 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2957
    ordered_query2567 mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 38 9 21 10 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2986 ordered_query0624 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1220_0654 :
    rowColumnCheck integerGrams directData pair1220 654 = true :=
  row_decoded_column integerGrams directData pair1220 pair0654 654 pair_query0654.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0654 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1220 pair0654 21 44 10 39 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1220.permutations
    pair_query0654.permutations (row_hnum_of_cached_queries integerGrams directData pair1220 pair0654 1220 654 69 2 5 3 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1220
    pair_query0654 holo_map069 holo_dim2 holo_nums2 entry_holo2_0073 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 10 39 44 138 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1417 ordered_query2657 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    39 10 44 207 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1446 ordered_query0714 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 10 39 21 207 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2958
    ordered_query2634 mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 39 10 21 138 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2987 ordered_query0691 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1220_0711 :
    rowColumnCheck integerGrams directData pair1220 711 = true :=
  row_decoded_column integerGrams directData pair1220 pair0711 711 pair_query0711.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0711 23865452385123749400000000000 0 4 ((-85120743424197757464970329240) +
    ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1220 pair0711 21 44 11 40 (-85120743424197757464970329240) (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100) pair_query1220.permutations
    pair_query0711.permutations (row_hnum_of_cached_queries integerGrams directData pair1220 pair0711 1220 711 69 2 5 4 14 1 1 (-85120743424197757464970329240) (-85120743424197757464970329240) _ _ IntegerQuarticData.holo2 pair_query1220
    pair_query0711 holo_map069 holo_dim2 holo_nums2 entry_holo2_0074 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 11 40 44 130 2 12 5 28 1 1 (-3142368142823558513124668100) (-3142368142823558513124668100)
    IntegerQuarticData.mixed2 ordered_query1418 ordered_query2724 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0341 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    40 11 44 199 4 2 0 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query1447 ordered_query0781 mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0012 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 11 40 21 199 4 5 3 6 1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4 ordered_query2959
    ordered_query2701 mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0033 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 40 11 21 130 2 14 3 28 1 1
    (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2 ordered_query2988 ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0395
    (by decide +kernel) )) scalar063_05)

theorem coefficient_1220_0767 :
    rowColumnCheck integerGrams directData pair1220 767 = true :=
  row_decoded_column integerGrams directData pair1220 pair0767 767 pair_query0767.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0767 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1220 pair0767 21 44 12 41 0 0 0 0 0 pair_query1220.permutations pair_query0767.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1220 pair0767 1220 767 69 2 5 9 14 1 (-1) 0 0 _ _ IntegerQuarticData.holo2 pair_query1220 pair_query0767 holo_map069 holo_dim2 holo_nums2 entry_holo2_0079 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    12 41 44 6 2 18 5 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1419 ordered_query2791 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0509 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 41 12 44 67 3 3 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1448 ordered_query0848 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 12 41 21 67 3 11 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query2960 ordered_query2768 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0208 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 41 12 21 6 2 14 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query2989 ordered_query0825 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0401 (by decide +kernel) )) scalar065_10)

theorem coefficient_1220_1220 :
    rowColumnCheck integerGrams directData pair1220 1220 = true :=
  row_decoded_column integerGrams directData pair1220 pair1220 1220 pair_query1220.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair1220 23865452385123749400000000000 16 4 (243486655917582350599125459660 +
    (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1220
    pair1220 21 44 21 44 243486655917582350599125459660 4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520 pair_query1220.permutations pair_query1220.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1220 pair1220 1220 1220 69 2 5 5 14 1 1 243486655917582350599125459660 243486655917582350599125459660 _ _ IntegerQuarticData.holo2 pair_query1220 pair_query1220 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0075 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 44 44 0 0 21 44 67 1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query2992 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1451 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 44
    21 44 69 2 5 5 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query1451 ordered_query1451 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0145 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 21 44 21 69 2 14 14 28 1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2 ordered_query2969
    ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0406 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 44 21 21 0 0 44 21 67 1 1
    4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0 ordered_query2992 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_2969 (by decide +kernel) )) scalar063_06)

theorem coefficient_1220_1515 :
    rowColumnCheck integerGrams directData pair1220 1515 = true :=
  row_decoded_column integerGrams directData pair1220 pair1515 1515 pair_query1515.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair1515 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1220 pair1515 21 44 28 45 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1220.permutations
    pair_query1515.permutations (row_hnum_of_cached_queries integerGrams directData pair1220 pair1515 1220 1515 69 2 5 6 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1220
    pair_query1515 holo_map069 holo_dim2 holo_nums2 entry_holo2_0076 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 28 45 44 32 1 35 27 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1435 ordered_query3059 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1427 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 45 28 44 101 3 6 5 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1452 ordered_query1920
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0113 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 28 45 21 101 3 13 12 18 (-1) (-1)
    (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2976 ordered_query3036 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0246 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 45 28 21 32 1 37 25 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
    ordered_query2993 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1505 (by decide +kernel) )) scalar063_00)

theorem coefficient_1220_1761 :
    rowColumnCheck integerGrams directData pair1220 1761 = true :=
  row_decoded_column integerGrams directData pair1220 pair1761 1761 pair_query1761.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair1761 23865452385123749400000000000 0 (-4) (237938596275763475867470140900 +
    ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1220 pair1761 21 44 35 46 237938596275763475867470140900 (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565) pair_query1220.permutations
    pair_query1761.permutations (row_hnum_of_cached_queries integerGrams directData pair1220 pair1761 1220 1761 69 2 5 7 14 1 1 237938596275763475867470140900 237938596275763475867470140900 _ _ IntegerQuarticData.holo2 pair_query1220
    pair_query1761 holo_map069 holo_dim2 holo_nums2 entry_holo2_0077 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 35 46 44 34 1 25 37 40 (-1) (-1) (-12567602871006323440400210565)
    (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query1442 ordered_query3126 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1037 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 46 35 44 103 3 5 6 18 (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query1453 ordered_query2389 mixed_map103
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0096 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 35 46 21 103 3 12 13 18 (-1) (-1) (-58670790496627915693334859885)
    (-58670790496627915693334859885) IntegerQuarticData.mixed3 ordered_query2983 ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0229 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 44 46 35 21 34 1 27 35 40 (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1 ordered_query2994 ordered_query2366
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1115 (by decide +kernel) )) scalar063_00)

theorem coefficient_1220_2083 :
    rowColumnCheck integerGrams directData pair1220 2083 = true :=
  row_decoded_column integerGrams directData pair1220 pair2083 2083 pair_query2083.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair2083 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1220 pair2083 21 44 47 62 0 0 0 0 0 pair_query1220.permutations pair_query2083.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1220 pair2083 1220 2083 69 2 5 10 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1220 pair_query2083 holo_map069 holo_dim2 holo_nums2 entry_holo2_0080 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    47 62 44 87 3 2 16 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1454 ordered_query4198 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0052 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 62 47 44 18 2 6 20 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1469 ordered_query3193 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0188 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 47 62 21 18 2 25 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query2995 ordered_query4175
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0715 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 62 47 21 87 3 15 7 18 (-1) 1 0 0
    IntegerQuarticData.mixed3 ordered_query3010 ordered_query3170 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0277 (by decide +kernel) )) scalar065_10)

theorem coefficient_1220_2154 :
    rowColumnCheck integerGrams directData pair1220 2154 = true :=
  row_decoded_column integerGrams directData pair1220 pair2154 2154 pair_query2154.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair2154 23865452385123749400000000000 0 (-4) (48051782847867806071640896320 +
    (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1220
    pair2154 21 44 51 63 48051782847867806071640896320 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 pair_query1220.permutations pair_query2154.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1220 pair2154 1220 2154 69 2 5 12 14 1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320 _ _ IntegerQuarticData.holo2 pair_query1220 pair_query2154 holo_map069
    holo_dim2 holo_nums2 entry_holo2_0082 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 51 63 44 83 3 3 16 18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
    ordered_query1458 ordered_query4265 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 63 51 44 22 3 3 14 18 1
    (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query1470 ordered_query3461 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 51 63 21 22 3 17 10 18 (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query2999
    ordered_query4242 First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 63 51 21 83 3 15 10
    18 (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3 ordered_query3011 ordered_query3438 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0280
    (by decide +kernel) )) scalar063_01)

theorem coefficient_1220_2163 :
    rowColumnCheck integerGrams directData pair1220 2163 = true :=
  row_decoded_column integerGrams directData pair1220 pair2163 2163 pair_query2163.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair2163 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1220 pair2163 21 44 52 57 0 0 0 0 0 pair_query1220.permutations pair_query2163.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1220 pair2163 1220 2163 69 2 5 11 14 1 1 0 0 _ _ IntegerQuarticData.holo2 pair_query1220 pair_query2163 holo_map069 holo_dim2 holo_nums2 entry_holo2_0081 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    52 57 44 19 2 6 24 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1459 ordered_query3863 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0192 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 57 52 44 86 3 2 14 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query1464 ordered_query3528 First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 52 57 21 86 3 17 7 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query3000 ordered_query3840
    First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0313 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 57 52 21 19 2 21 15 28 (-1) 1 0 0
    IntegerQuarticData.mixed2 ordered_query3005 ordered_query3505 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0603 (by decide +kernel) )) scalar065_10)

theorem coefficient_1220_2181 :
    rowColumnCheck integerGrams directData pair1220 2181 = true :=
  row_decoded_column integerGrams directData pair1220 pair2181 2181 pair_query2181.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair2181 23865452385123749400000000000 0 4 ((-48051782847867806071640896320) +
    ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams
    directData pair1220 pair2181 21 44 53 61 (-48051782847867806071640896320) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) pair_query1220.permutations
    pair_query2181.permutations (row_hnum_of_cached_queries integerGrams directData pair1220 pair2181 1220 2181 69 2 5 13 14 1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320) _ _ IntegerQuarticData.holo2 pair_query1220
    pair_query2181 holo_map069 holo_dim2 holo_nums2 entry_holo2_0083 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 53 61 44 23 3 3 16 18 1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query1460 ordered_query4131 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0070 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    61 53 44 82 3 3 14 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query1468 ordered_query3595 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0068 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 44 53 61 21 82 3 17 10 18 (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920)
    IntegerQuarticData.mixed3 ordered_query3001 ordered_query4108 First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0316 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 44 61 53 21 23 3 15 10 18 (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3 ordered_query3009 ordered_query3572 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0280 (by decide +kernel) )) scalar063_02)

theorem coefficient_1221_0546 :
    rowColumnCheck integerGrams directData pair1221 546 = true :=
  row_decoded_column integerGrams directData pair1221 pair0546 546 pair_query0546.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair0546 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1221 pair0546 21 45 8 46 0 0 0 0 0 pair_query1221.permutations pair_query0546.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1221 pair0546 1221 546 101 3 6 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1221 pair_query0546 holo_map101 holo_dim3 holo_nums3 entry_holo3_0054 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    8 46 45 2 1 15 37 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1415 ordered_query3127 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0637 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 46 8 45 103 3 5 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1453 ordered_query0581 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0090 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 8 46 21 103 3 11 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3023 ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0211 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 46 8 21 2 1 27 5 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3061 ordered_query0557
    First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1085 (by decide +kernel) )) scalar065_10)

theorem coefficient_1221_1221 :
    rowColumnCheck integerGrams directData pair1221 1221 = true :=
  row_decoded_column integerGrams directData pair1221 pair1221 1221 pair_query1221.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair1221 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1221
    pair1221 21 45 21 45 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1221.permutations pair_query1221.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1221 pair1221 1221 1221 101 3 6 6 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1221 pair_query1221 holo_map101
    holo_dim3 holo_nums3 entry_holo3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 45 45 0 0 21 45 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query3060 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1452 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 45
    21 45 101 3 6 6 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1452 ordered_query1452 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0114 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 21 45 21 101 3 12 12 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985
    IntegerQuarticData.mixed3 ordered_query3036 ordered_query3036 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0228 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 45 45 21 21 0 0 45 21 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3060 ordered_query1428 First066Data.first066_mixed_map000
    First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_3036 (by decide +kernel) )) scalar056_13)

theorem coefficient_1221_1514 :
    rowColumnCheck integerGrams directData pair1221 1514 = true :=
  row_decoded_column integerGrams directData pair1221 pair1514 1514 pair_query1514.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair1514 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1221
    pair1514 21 45 28 44 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1221.permutations pair_query1514.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1221 pair1514 1221 1514 101 3 6 5 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1221 pair_query1514
    holo_map101 holo_dim3 holo_nums3 entry_holo3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 28 44 45 32 1 35 37 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1435 ordered_query2993 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1437 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 44 28 45 69 2 5 6 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1451 ordered_query1921 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0146 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 28 44 21 69 2 15 14 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3043 ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0434 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45
    44 28 21 32 1 27 25 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3059 ordered_query1897 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1105 (by decide +kernel) )) scalar036_01)

theorem coefficient_1221_1587 :
    rowColumnCheck integerGrams directData pair1221 1587 = true :=
  row_decoded_column integerGrams directData pair1221 pair1587 1587 pair_query1587.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair1587 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1221 pair1587 21 45 30 42 0 0 0 0 0 pair_query1221.permutations pair_query1587.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1221 pair1587 1221 1587 101 3 6 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1221 pair_query1587 holo_map101 holo_dim3 holo_nums3 entry_holo3_0055 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    30 42 45 102 2 21 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1437 ordered_query2859 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0593 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 42 30 45 3 2 6 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1449 ordered_query2055 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 30 42 21 3 2 18 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3045 ordered_query2835
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 42 30 21 102 2 14 24 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3057 ordered_query2031 mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0416 (by decide +kernel) )) scalar065_10)

theorem coefficient_1221_1726 :
    rowColumnCheck integerGrams directData pair1221 1726 = true :=
  row_decoded_column integerGrams directData pair1221 pair1726 1726 pair_query1726.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair1726 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1221 pair1726 21 45 34 43 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1221.permutations
    pair_query1726.permutations (row_hnum_of_cached_queries integerGrams directData pair1221 pair1726 1221 1726 101 3 6 3 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1221
    pair_query1726 holo_map101 holo_dim3 holo_nums3 entry_holo3_0057 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 34 43 45 98 2 22 5 28 1 1 (-2556943669287072203584182165) (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1441 ordered_query2926 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    43 34 45 7 3 3 6 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1450 ordered_query2323 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 34 43 21 7 3 12 10 18 1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3049
    ordered_query2902 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 43 34 21 98 2 14 27 28 1 1
    (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3058 ordered_query2299 mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0419
    (by decide +kernel) )) scalar056_02)

theorem coefficient_1221_1752 :
    rowColumnCheck integerGrams directData pair1221 1752 = true :=
  row_decoded_column integerGrams directData pair1221 pair1752 1752 pair_query1752.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair1752 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1221 pair1752 21 45 35 37 0 0 0 0 0 pair_query1221.permutations pair_query1752.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1221 pair1752 1221 1752 101 3 6 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1221 pair_query1752 holo_map101 holo_dim3 holo_nums3 entry_holo3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    35 37 45 34 1 25 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1442 ordered_query2524 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1007 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 37 35 45 71 3 2 6 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1444 ordered_query2390 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0042 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 35 37 21 71 3 12 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3050 ordered_query2500 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0223 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 37 35 21 34 1 17 35 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3052 ordered_query2366
    First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0715 (by decide +kernel) )) scalar065_10)

theorem coefficient_1221_1787 :
    rowColumnCheck integerGrams directData pair1221 1787 = true :=
  row_decoded_column integerGrams directData pair1221 pair1787 1787 pair_query1787.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair1787 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1221
    pair1787 21 45 36 41 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1221.permutations pair_query1787.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1221 pair1787 1221 1787 101 3 6 4 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1221 pair_query1787
    holo_map101 holo_dim3 holo_nums3 entry_holo3_0058 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 36 41 45 38 2 22 5 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query1443 ordered_query2792 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0621 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    41 36 45 67 3 3 6 18 (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1448 ordered_query2457 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0060 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 36 41 21 67 3 12 10 18 1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3051
    ordered_query2768 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0226 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 41 36 21 38 2 14 27 28 1 (-1)
    (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3056 ordered_query2433 mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0419
    (by decide +kernel) )) scalar056_06)

theorem coefficient_1221_2172 :
    rowColumnCheck integerGrams directData pair1221 2172 = true :=
  row_decoded_column integerGrams directData pair1221 pair2172 2172 pair_query2172.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair2172 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1221
    pair2172 21 45 52 66 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1221.permutations pair_query2172.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1221 pair2172 1221 2172 101 3 6 7 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1221 pair_query2172 holo_map101
    holo_dim3 holo_nums3 entry_holo3_0061 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 52 66 45 19 2 6 27 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1459 ordered_query4467 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0195 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 66
    52 45 118 3 5 14 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1473 ordered_query3529 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0104 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 52 66 21 118 3 17 13 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970
    IntegerQuarticData.mixed3 ordered_query3067 ordered_query4443 First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0319 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 45 66 52 21 19 2 22 15 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3081 ordered_query3505 First066Data.first066_mixed_map019
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0631 (by decide +kernel) )) scalar056_06)

theorem coefficient_1221_2218 :
    rowColumnCheck integerGrams directData pair1221 2218 = true :=
  row_decoded_column integerGrams directData pair1221 pair2218 2218 pair_query2218.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair2218 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1221 pair2218 21 45 56 62 147157591617111481757282916270 (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970) pair_query1221.permutations
    pair_query2218.permutations (row_hnum_of_cached_queries integerGrams directData pair1221 pair2218 1221 2218 101 3 6 8 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1221
    pair_query2218 holo_map101 holo_dim3 holo_nums3 entry_holo3_0062 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 56 62 45 119 3 5 16 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1463 ordered_query4199 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0106 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 62 56 45 18 2 6 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query1469 ordered_query3797
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0191 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 56 62 21 18 2 26 15 28 (-1) 1
    2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3071 ordered_query4175 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0743 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 45 62 56 21 119 3 15 13 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
    ordered_query3077 ordered_query3773 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0283 (by decide +kernel) )) scalar056_01)

theorem coefficient_1222_0545 :
    rowColumnCheck integerGrams directData pair1222 545 = true :=
  row_decoded_column integerGrams directData pair1222 pair0545 545 pair_query0545.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1222 pair0545 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1222 pair0545 21 46 8 45 0 0 0 0 0 pair_query1222.permutations pair_query0545.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1222 pair0545 1222 545 103 3 5 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1222 pair_query0545 holo_map103 holo_dim3 holo_nums3 entry_holo3_0045 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    8 45 46 2 1 15 27 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1415 ordered_query3061 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0627 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 45 8 46 101 3 6 0 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1452 ordered_query0582 First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0108 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 8 45 21 101 3 11 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3090 ordered_query3036
    First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0210 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 45 8 21 2 1 37 5 40 1 1 0 0
    IntegerQuarticData.mixed1 ordered_query3127 ordered_query0557 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1485 (by decide +kernel) )) scalar065_10)

theorem coefficient_1222_1222 :
    rowColumnCheck integerGrams directData pair1222 1222 = true :=
  row_decoded_column integerGrams directData pair1222 pair1222 1222 pair_query1222.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1222 pair1222 23865452385123749400000000000 16 4 (152726873094396578922040766670 +
    (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1222
    pair1222 21 46 21 46 152726873094396578922040766670 5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680 pair_query1222.permutations pair_query1222.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1222 pair1222 1222 1222 103 3 5 5 9 (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670 _ _ IntegerQuarticData.holo3 pair_query1222 pair_query1222 holo_map103
    holo_dim3 holo_nums3 entry_holo3_0050 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 46 46 0 0 21 46 67 1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query3128 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1453 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 46
    21 46 103 3 5 5 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query1453 ordered_query1453 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0095 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 21 46 21 103 3 13 13 18 (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3 ordered_query3103
    ordered_query3103 mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0247 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 46 21 21 0 0 46 21 67 1 1
    5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0 ordered_query3128 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3103 (by decide +kernel) )) scalar056_13)

theorem coefficient_1222_1307 :
    rowColumnCheck integerGrams directData pair1222 1307 = true :=
  row_decoded_column integerGrams directData pair1222 pair1307 1307 pair_query1307.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1222 pair1307 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1222 pair1307 21 46 23 42 0 0 0 0 0 pair_query1222.permutations pair_query1307.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1222 pair1307 1222 1307 103 3 5 1 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1222 pair_query1307 holo_map103 holo_dim3 holo_nums3 entry_holo3_0046 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    23 42 46 100 2 25 5 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query1430 ordered_query2860 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0705 (by decide +kernel)
    ) (row_knum_of_cached_queries integerGrams directData 21 42 23 46 3 2 6 8 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1449 ordered_query1587 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0176 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 23 42 21 3 2 19 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3105 ordered_query2835
    First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0547 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 42 23 21 100 2 14 20 28 1 (-1) 0 0
    IntegerQuarticData.mixed2 ordered_query3124 ordered_query1562 First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0412 (by decide +kernel) )) scalar065_10)

theorem coefficient_1222_1474 :
    rowColumnCheck integerGrams directData pair1222 1474 = true :=
  row_decoded_column integerGrams directData pair1222 pair1474 1474 pair_query1474.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1222 pair1474 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1222
    pair1474 21 46 27 43 (-147157591617111481757282916270) 2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165 pair_query1222.permutations pair_query1474.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1222 pair1474 1222 1474 103 3 5 3 9 (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1222 pair_query1474
    holo_map103 holo_dim3 holo_nums3 entry_holo3_0048 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 27 43 46 96 2 26 5 28 1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
    ordered_query1434 ordered_query2927 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 43
    27 46 7 3 3 5 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query1450 ordered_query1855 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 27 43 21 7 3 13 10 18 1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3109
    ordered_query2902 mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 43 27 21 96 2 14 23 28 1 1
    2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query3125 ordered_query1830 First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0415 (by decide +kernel) )) scalar056_06)

theorem coefficient_1222_1507 :
    rowColumnCheck integerGrams directData pair1222 1507 = true :=
  row_decoded_column integerGrams directData pair1222 pair1507 1507 pair_query1507.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1222 pair1507 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1222 pair1507 21 46 28 37 0 0 0 0 0 pair_query1222.permutations pair_query1507.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1222 pair1507 1222 1507 103 3 5 2 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1222 pair_query1507 holo_map103 holo_dim3 holo_nums3 entry_holo3_0047 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    28 37 46 32 1 35 7 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1435 ordered_query2525 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1407 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 37 28 46 71 3 2 5 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1444 ordered_query1922 mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0041 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 28 37 21 71 3 13 7 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3110 ordered_query2500 mixed_map071 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0241 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 37 28 21 32 1 17 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3119 ordered_query1897
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0705 (by decide +kernel) )) scalar065_10)

theorem coefficient_1222_1549 :
    rowColumnCheck integerGrams directData pair1222 1549 = true :=
  row_decoded_column integerGrams directData pair1222 pair1549 1549 pair_query1549.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1222 pair1549 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1222 pair1549 21 46 29 41 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1222.permutations
    pair_query1549.permutations (row_hnum_of_cached_queries integerGrams directData pair1222 pair1549 1222 1549 103 3 5 4 9 (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1222
    pair_query1549 holo_map103 holo_dim3 holo_nums3 entry_holo3_0049 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 29 41 46 36 2 26 5 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1436 ordered_query2793 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0733 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 41 29 46 67 3 3 5 18 (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1448 ordered_query1989 mixed_map067 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0059 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 29 41 21 67 3 13 10 18 1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970)
    IntegerQuarticData.mixed3 ordered_query3111 ordered_query2768 mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0244 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    41 29 21 36 2 14 23 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3123 ordered_query1964 First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0415 (by decide +kernel) )) scalar056_02)

theorem coefficient_1222_1759 :
    rowColumnCheck integerGrams directData pair1222 1759 = true :=
  row_decoded_column integerGrams directData pair1222 pair1759 1759 pair_query1759.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1222 pair1759 23865452385123749400000000000 0 4 ((-147178812726996483213160830450) +
    (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1222
    pair1759 21 46 35 44 (-147178812726996483213160830450) 16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825 pair_query1222.permutations pair_query1759.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1222 pair1759 1222 1759 103 3 5 6 9 (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450) _ _ IntegerQuarticData.holo3 pair_query1222 pair_query1759
    holo_map103 holo_dim3 holo_nums3 entry_holo3_0051 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 35 44 46 34 1 25 27 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825
    IntegerQuarticData.mixed1 ordered_query1442 ordered_query2994 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1027 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 44 35 46 69 2 5 7 28 1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2 ordered_query1451 ordered_query2391 mixed_map069 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0147 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 35 44 21 69 2 16 14 28 1 1 9364787608797905409387662400 9364787608797905409387662400
    IntegerQuarticData.mixed2 ordered_query3117 ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0462 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46
    44 35 21 34 1 37 35 40 (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1 ordered_query3126 ordered_query2366 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1
    First066Data.first066_mixed_nums1 entry_mixed1_1515 (by decide +kernel) )) scalar036_01)

theorem coefficient_1222_2171 :
    rowColumnCheck integerGrams directData pair1222 2171 = true :=
  row_decoded_column integerGrams directData pair1222 pair2171 2171 pair_query2171.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1222 pair2171 23865452385123749400000000000 0 (-4) (147157591617111481757282916270 +
    ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1222 pair2171 21 46 52 65 147157591617111481757282916270 (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165) pair_query1222.permutations
    pair_query2171.permutations (row_hnum_of_cached_queries integerGrams directData pair1222 pair2171 1222 2171 103 3 5 7 9 (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270 _ _ IntegerQuarticData.holo3 pair_query1222
    pair_query2171 holo_map103 holo_dim3 holo_nums3 entry_holo3_0052 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 52 65 46 19 2 6 26 28 1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165)
    IntegerQuarticData.mixed2 ordered_query1459 ordered_query4401 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0194 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 65 52 46 116 3 6 14 18 (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query1472 ordered_query3530 First066Data.first066_mixed_map116
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0122 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 52 65 21 116 3 17 12 18 (-1) (-1) (-23290947369021169875057275970)
    (-23290947369021169875057275970) IntegerQuarticData.mixed3 ordered_query3134 ordered_query4376 First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0318 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 46 65 52 21 19 2 23 15 28 (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2 ordered_query3147 ordered_query3505
    First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0659 (by decide +kernel) )) scalar056_02)

theorem coefficient_1222_2207 :
    rowColumnCheck integerGrams directData pair1222 2207 = true :=
  row_decoded_column integerGrams directData pair1222 pair2207 2207 pair_query2207.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1222 pair2207 23865452385123749400000000000 0 4 ((-147157591617111481757282916270) +
    (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1222
    pair2207 21 46 55 62 (-147157591617111481757282916270) 23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970 pair_query1222.permutations pair_query2207.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1222 pair2207 1222 2207 103 3 5 8 9 (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270) _ _ IntegerQuarticData.holo3 pair_query1222 pair_query2207 holo_map103
    holo_dim3 holo_nums3 entry_holo3_0053 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 55 62 46 117 3 6 16 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
    ordered_query1462 ordered_query4200 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0124 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 62
    55 46 18 2 6 22 28 1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2 ordered_query1469 ordered_query3731 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0190 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 46 55 62 21 18 2 27 15 28 (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165
    IntegerQuarticData.mixed2 ordered_query3137 ordered_query4175 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0771 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 46 62 55 21 117 3 15 12 18 (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3 ordered_query3144 ordered_query3706 First066Data.first066_mixed_map117
    First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0282 (by decide +kernel) )) scalar056_05)

theorem coefficient_1223_0554 :
    rowColumnCheck integerGrams directData pair1223 554 = true :=
  row_decoded_column integerGrams directData pair1223 pair0554 554 pair_query0554.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1223 pair0554 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1223
    pair0554 21 47 8 54 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1223.permutations pair_query0554.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1223 pair0554 1223 554 87 3 2 0 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1223 pair_query0554 holo_map087
    holo_dim3 holo_nums3 entry_holo3_0018 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 8 54 47 2 1 15 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1415 ordered_query3665 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0618 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54
    8 47 85 2 5 1 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1461 ordered_query0583 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0141
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 8 54 21 85 2 10 14 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3157 ordered_query3639 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0294 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 54 8 21 2 1 8 5 40 1 1 418479029824156135495560900
    418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3203 ordered_query0557 First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0325 (by decide +kernel) ))
    scalar036_02)

theorem coefficient_1223_0988 :
    rowColumnCheck integerGrams directData pair1223 988 = true :=
  row_decoded_column integerGrams directData pair1223 pair0988 988 pair_query0988.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1223 pair0988 23865452385123749400000000000 0 4 ((-96808015249798829579142509970) +
    ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1223
    pair0988 21 47 16 52 (-96808015249798829579142509970) (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900 pair_query1223.permutations pair_query0988.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1223 pair0988 1223 988 87 3 2 1 9 1 1 (-96808015249798829579142509970) (-96808015249798829579142509970) _ _ IntegerQuarticData.holo3 pair_query1223 pair_query0988 holo_map087
    holo_dim3 holo_nums3 entry_holo3_0019 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 16 52 47 68 1 14 18 40 1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
    ordered_query1423 ordered_query3531 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0578 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 52 16 47 19 2 6 1 28 1 1
    664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query1459 ordered_query1119 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0169 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 16 52 21 19 2 10 15 28 1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2 ordered_query3165
    ordered_query3505 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0295 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 52 16 21 68 1 8 4 40
    1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1 ordered_query3201 ordered_query1093 mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0324
    (by decide +kernel) )) scalar036_02)

theorem coefficient_1223_1183 :
    rowColumnCheck integerGrams directData pair1223 1183 = true :=
  row_decoded_column integerGrams directData pair1223 pair1183 1183 pair_query1183.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1223 pair1183 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1223 pair1183 21 47 20 53 0 0 0 0 0 pair_query1223.permutations pair_query1183.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1223 pair1183 1223 1183 87 3 2 3 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1223 pair_query1183 holo_map087 holo_dim3 holo_nums3 entry_holo3_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    20 53 47 64 1 24 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1427 ordered_query3598 mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0978 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 53 20 47 23 3 3 2 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query1460 ordered_query1387 mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 20 53 21 23 3 7 10 18 1 1 0 0 IntegerQuarticData.mixed3 ordered_query3169 ordered_query3572 mixed_map023 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 53 20 21 64 1 8 34 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3202 ordered_query1361 mixed_map064
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0354 (by decide +kernel) )) scalar065_10)

theorem coefficient_1223_1223 :
    rowColumnCheck integerGrams directData pair1223 1223 = true :=
  row_decoded_column integerGrams directData pair1223 pair1223 1223 pair_query1223.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1223 pair1223 23865452385123749400000000000 16 4 (199164090613591000243996319670 +
    ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560))))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData
    pair1223 pair1223 21 47 21 47 199164090613591000243996319670 (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560) pair_query1223.permutations
    pair_query1223.permutations (row_hnum_of_cached_queries integerGrams directData pair1223 pair1223 1223 1223 87 3 2 2 9 1 1 199164090613591000243996319670 199164090613591000243996319670 _ _ IntegerQuarticData.holo3 pair_query1223
    pair_query1223 holo_map087 holo_dim3 holo_nums3 entry_holo3_0020 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 47 47 0 0 21 47 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560)
    IntegerQuarticData.mixed0 ordered_query1428 ordered_query3196 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1454 (by decide +kernel) ) (row_knum_of_cached_queries
    integerGrams directData 21 47 21 47 87 3 2 2 18 1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3 ordered_query1454 ordered_query1454 mixed_map087 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0038 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 21 47 21 87 3 7 7 18 1 1 64682748180780454786809397650 64682748180780454786809397650
    IntegerQuarticData.mixed3 ordered_query3170 ordered_query3170 mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0133 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47
    47 21 21 0 0 47 21 67 1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0 ordered_query3196 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0
    First066Data.first066_mixed_nums0 entry_mixed0_3170 (by decide +kernel) )) scalar036_03)

theorem coefficient_1223_1272 :
    rowColumnCheck integerGrams directData pair1223 1272 = true :=
  row_decoded_column integerGrams directData pair1223 pair1272 1272 pair_query1272.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1223 pair1272 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1223 pair1272 21 47 22 51 0 0 0 0 0 pair_query1223.permutations pair_query1272.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1223 pair1272 1223 1272 87 3 2 4 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1223 pair_query1272 holo_map087 holo_dim3 holo_nums3 entry_holo3_0022 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    22 51 47 4 1 24 18 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query1429 ordered_query3464 mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0978 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 51 22 47 83 3 3 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1458 ordered_query1521 mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0056 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 22 51 21 83 3 7 10 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3171 ordered_query3438 mixed_map083 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0136 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 51 22 21 4 1 8 34 40 1 1 0 0 IntegerQuarticData.mixed1 ordered_query3200 ordered_query1495 mixed_map004
    First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0354 (by decide +kernel) )) scalar065_10)

theorem coefficient_1223_1526 :
    rowColumnCheck integerGrams directData pair1223 1526 = true :=
  row_decoded_column integerGrams directData pair1223 pair1526 1526 pair_query1526.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1223 pair1526 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1223 pair1526 21 47 28 56 0 0 0 0 0 pair_query1223.permutations pair_query1526.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1223 pair1526 1223 1526 87 3 2 5 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1223 pair_query1526 holo_map087 holo_dim3 holo_nums3 entry_holo3_0023 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 28
    56 47 32 1 35 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1435 ordered_query3799 First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1418 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 56 28 47 119 3 5 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1463 ordered_query1923 mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
    entry_mixed3_0092 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 28 56 21 119 3 7 13 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3177 ordered_query3773 mixed_map119 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0139 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 56 28 21 32 1 8 25 40 1 (-1) 0 0 IntegerQuarticData.mixed1 ordered_query3205 ordered_query1897
    First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0345 (by decide +kernel) )) scalar065_10)

theorem coefficient_1223_1770 :
    rowColumnCheck integerGrams directData pair1223 1770 = true :=
  row_decoded_column integerGrams directData pair1223 pair1770 1770 pair_query1770.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1223 pair1770 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1223 pair1770 21 47 35 55 0 0 0 0 0 pair_query1223.permutations pair_query1770.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1223 pair1770 1223 1770 87 3 2 6 9 1 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1223 pair_query1770 holo_map087 holo_dim3 holo_nums3 entry_holo3_0024 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 35
    55 47 34 1 25 18 40 (-1) 1 0 0 IntegerQuarticData.mixed1 ordered_query1442 ordered_query3732 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_1018 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 55 35 47 117 3 6 2 18 (-1) 1 0 0 IntegerQuarticData.mixed3 ordered_query1462 ordered_query2392 First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3
    First066Data.first066_mixed_nums3 entry_mixed3_0110 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 35 55 21 117 3 7 12 18 1 (-1) 0 0 IntegerQuarticData.mixed3 ordered_query3184 ordered_query3706
    First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3 entry_mixed3_0138 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 55 35 21 34 1 8 35 40 1 (-1) 0 0
    IntegerQuarticData.mixed1 ordered_query3204 ordered_query2366 First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1 entry_mixed1_0355 (by decide +kernel) )) scalar065_10)

theorem coefficient_1223_1975 :
    rowColumnCheck integerGrams directData pair1223 1975 = true :=
  row_decoded_column integerGrams directData pair1223 pair1975 1975 pair_query1975.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1223 pair1975 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1223 pair1975 21 47 42 64 0 0 0 0 0 pair_query1223.permutations pair_query1975.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1223 pair1975 1223 1975 87 3 2 7 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1223 pair_query1975 holo_map087 holo_dim3 holo_nums3 entry_holo3_0025 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    42 64 47 3 2 6 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1449 ordered_query4335 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 64 42 47 84 2 5 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1471 ordered_query2861 First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 42 64 21 84 2 20 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3191 ordered_query4309
    First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 64 42 21 3 2 20 15 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3213 ordered_query2835 First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) )) scalar065_10)

theorem coefficient_1223_2020 :
    rowColumnCheck integerGrams directData pair1223 2020 = true :=
  row_decoded_column integerGrams directData pair1223 pair2020 2020 pair_query2020.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1223 pair2020 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1223 pair2020 21 47 44 62 0 0 0 0 0 pair_query1223.permutations pair_query2020.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1223 pair2020 1223 2020 87 3 2 8 9 1 (-1) 0 0 _ _ IntegerQuarticData.holo3 pair_query1223 pair_query2020 holo_map087 holo_dim3 holo_nums3 entry_holo3_0026 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    44 62 47 69 2 5 25 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1451 ordered_query4201 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0165 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 62 44 47 18 2 6 25 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1469 ordered_query2995 First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0193 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 44 62 21 18 2 20 15 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3193 ordered_query4175
    First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0575 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 47 62 44 21 69 2 20 14 28 1 1 0 0
    IntegerQuarticData.mixed2 ordered_query3211 ordered_query2969 mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0574 (by decide +kernel) )) scalar065_10)

theorem coefficient_1224_0612 :
    rowColumnCheck integerGrams directData pair1224 612 = true :=
  row_decoded_column integerGrams directData pair1224 pair0612 612 pair_query0612.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1224 pair0612 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1224
    pair0612 21 48 9 54 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1224.permutations pair_query0612.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1224 pair0612 1224 612 95 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1224 pair_query0612 holo_map095
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 9 54 48 10 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1416 ordered_query3666 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54 9 48 85 2 5 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1461 ordered_query0651 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0142
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 9 54 21 85 2 11 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3225 ordered_query3639 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0322 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 54 9 21 10 2 6 3 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3270 ordered_query0624 mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0171 (by decide +kernel) )) scalar036_00)

theorem coefficient_1224_1038 :
    rowColumnCheck integerGrams directData pair1224 1038 = true :=
  row_decoded_column integerGrams directData pair1224 pair1038 1038 pair_query1038.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1224 pair1038 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1224
    pair1038 21 48 17 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1224.permutations pair_query1038.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1224 pair1038 1224 1038 95 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1224 pair_query1038 holo_map095
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 17 52 48 76 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1424 ordered_query3532 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 52 17 48 19 2 6 2 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1459 ordered_query1187 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0170 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 17 52 21 19 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3233
    ordered_query3505 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 52 17 21 76 2 6 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3268 ordered_query1160 mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0170
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1224_1224 :
    rowColumnCheck integerGrams directData pair1224 1224 = true :=
  row_decoded_column integerGrams directData pair1224 pair1224 1224 pair_query1224.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1224 pair1224 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1224
    pair1224 21 48 21 48 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1224.permutations pair_query1224.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1224 pair1224 1224 1224 95 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1224 pair_query1224 holo_map095
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 48 48 0 0 21 48 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query3264 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1455 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 48
    21 48 95 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1455 ordered_query1455 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 21 48 21 95 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3237
    ordered_query3237 mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 48 48 21 21 0 0 48 21 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3264 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3237 (by decide +kernel) )) scalar036_04)

theorem coefficient_1225_0669 :
    rowColumnCheck integerGrams directData pair1225 669 = true :=
  row_decoded_column integerGrams directData pair1225 pair0669 669 pair_query0669.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1225 pair0669 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1225
    pair0669 21 49 10 54 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1225.permutations pair_query0669.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1225 pair0669 1225 669 223 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1225 pair_query0669 holo_map223
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 10 54 49 138 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1417 ordered_query3667 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54 10 49 85 2 5 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1461 ordered_query0719 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0143
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 10 54 21 85 2 12 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3293 ordered_query3639 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0350 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 54 10 21 138 2 6 3 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3337 ordered_query0691 mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0171 (by decide +kernel) )) scalar036_00)

theorem coefficient_1225_1087 :
    rowColumnCheck integerGrams directData pair1225 1087 = true :=
  row_decoded_column integerGrams directData pair1225 pair1087 1087 pair_query1087.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1225 pair1087 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1225
    pair1087 21 49 18 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1225.permutations pair_query1087.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1225 pair1087 1225 1087 223 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1225 pair_query1087 holo_map223
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 18 52 49 204 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1425 ordered_query3533 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 52 18 49 19 2 6 3 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1459 ordered_query1255 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0171 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 18 52 21 19 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3301
    ordered_query3505 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 52 18 21 204 2 6 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3335 ordered_query1227 mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0170
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1225_1225 :
    rowColumnCheck integerGrams directData pair1225 1225 = true :=
  row_decoded_column integerGrams directData pair1225 pair1225 1225 pair_query1225.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1225 pair1225 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1225
    pair1225 21 49 21 49 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1225.permutations pair_query1225.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1225 pair1225 1225 1225 223 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1225 pair_query1225 holo_map223
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 49 49 0 0 21 49 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query3332 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1456 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 49
    21 49 223 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1456 ordered_query1456 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 21 49 21 223 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3304
    ordered_query3304 mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 49 49 21 21 0 0 49 21 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3332 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3304 (by decide +kernel) )) scalar036_04)

theorem coefficient_1226_0725 :
    rowColumnCheck integerGrams directData pair1226 725 = true :=
  row_decoded_column integerGrams directData pair1226 pair0725 725 pair_query0725.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1226 pair0725 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1226
    pair0725 21 50 11 54 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1226.permutations pair_query0725.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1226 pair0725 1226 725 215 4 2 0 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1226 pair_query0725 holo_map215
    holo_dim4 holo_nums4 entry_holo4_0006 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 11 54 50 130 2 12 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1418 ordered_query3668 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0351 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 54 11 50 85 2 5 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1461 ordered_query0787 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0144
    (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 11 54 21 85 2 13 14 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3361 ordered_query3639 mixed_map085
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0378 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 54 11 21 130 2 6 3 28 1 1 3909036296537834856024804030
    3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3404 ordered_query0758 mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0171 (by decide +kernel) )) scalar036_00)

theorem coefficient_1226_1135 :
    rowColumnCheck integerGrams directData pair1226 1135 = true :=
  row_decoded_column integerGrams directData pair1226 pair1135 1135 pair_query1135.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1226 pair1135 23865452385123749400000000000 0 4 ((-111097954726646337024099216120) +
    (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1226
    pair1135 21 50 19 52 (-111097954726646337024099216120) 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 pair_query1226.permutations pair_query1135.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1226 pair1135 1226 1135 215 4 2 1 3 1 1 (-111097954726646337024099216120) (-111097954726646337024099216120) _ _ IntegerQuarticData.holo4 pair_query1226 pair_query1135 holo_map215
    holo_dim4 holo_nums4 entry_holo4_0007 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 19 52 50 196 2 11 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
    ordered_query1426 ordered_query3534 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0323 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 52 19 50 19 2 6 4 28 1 1
    3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query1459 ordered_query1323 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0172 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 19 52 21 19 2 13 15 28 1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3369
    ordered_query3505 First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0379 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 52 19 21 196 2 6 2 28
    1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2 ordered_query3402 ordered_query1294 mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0170
    (by decide +kernel) )) scalar036_00)

theorem coefficient_1226_1226 :
    rowColumnCheck integerGrams directData pair1226 1226 = true :=
  row_decoded_column integerGrams directData pair1226 pair1226 1226 pair_query1226.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1226 pair1226 23865452385123749400000000000 16 4 (227743969439625515116029465312 +
    (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552)))) rfl (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1226
    pair1226 21 50 21 50 227743969439625515116029465312 13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552 pair_query1226.permutations pair_query1226.permutations
    (row_hnum_of_cached_queries integerGrams directData pair1226 pair1226 1226 1226 215 4 2 2 3 1 1 227743969439625515116029465312 227743969439625515116029465312 _ _ IntegerQuarticData.holo4 pair_query1226 pair_query1226 holo_map215
    holo_dim4 holo_nums4 entry_holo4_0008 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 21 50 50 0 0 21 50 67 1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
    ordered_query1428 ordered_query3400 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0 entry_mixed0_1457 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21 50
    21 50 215 4 2 2 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query1457 ordered_query1457 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
    entry_mixed4_0014 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 21 50 21 215 4 3 3 6 1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4 ordered_query3371
    ordered_query3371 mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4 entry_mixed4_0021 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 50 50 21 21 0 0 50 21 67 1 1
    13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0 ordered_query3400 ordered_query1428 First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
    entry_mixed0_3371 (by decide +kernel) )) scalar036_04)

theorem coefficient_1227_0780 :
    rowColumnCheck integerGrams directData pair1227 780 = true :=
  row_decoded_column integerGrams directData pair1227 pair0780 780 pair_query0780.decode (row_coefficient_of_phase_gram_values integerGrams directData pair1227 pair0780 23865452385123749400000000000 0 0 (0 + (0 + (0 + (0 + 0)))) rfl
    (by decide +kernel) (by decide +kernel) (row_gram_two_two_values integerGrams directData pair1227 pair0780 21 51 12 54 0 0 0 0 0 pair_query1227.permutations pair_query0780.permutations (row_hnum_of_cached_queries integerGrams directData
    pair1227 pair0780 1227 780 83 3 3 0 9 (-1) 1 0 0 _ _ IntegerQuarticData.holo3 pair_query1227 pair_query0780 holo_map083 holo_dim3 holo_nums3 entry_holo3_0027 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 21
    12 54 51 6 2 18 15 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query1419 ordered_query3669 mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0519 (by decide +kernel) )
    (row_knum_of_cached_queries integerGrams directData 21 54 12 51 85 2 5 9 28 1 (-1) 0 0 IntegerQuarticData.mixed2 ordered_query1461 ordered_query0855 mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
    entry_mixed2_0149 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 12 54 21 85 2 18 14 28 (-1) 1 0 0 IntegerQuarticData.mixed2 ordered_query3429 ordered_query3639 mixed_map085 First066Data.first066_mixed_dim2
    First066Data.first066_mixed_nums2 entry_mixed2_0518 (by decide +kernel) ) (row_knum_of_cached_queries integerGrams directData 51 54 12 21 6 2 6 9 28 1 1 0 0 IntegerQuarticData.mixed2 ordered_query3471 ordered_query0825 mixed_map006
    First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2 entry_mixed2_0177 (by decide +kernel) )) scalar065_10)

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
